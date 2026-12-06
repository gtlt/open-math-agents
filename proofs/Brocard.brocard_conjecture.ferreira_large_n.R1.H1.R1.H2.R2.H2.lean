import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2
import Mathlib

/-! # Counting and weighting composite prime powers above a square -/

open Finset

namespace Brocard

private theorem separated {a b k x : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hk : 2 ≤ k) (hx : x^2 < a^k) : x*(x+1) ≤ b^k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  let s := a^(1+t)
  have hs : a^(2+t) ≤ s^2 := by
    dsimp [s]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha (by omega)
  have hxs : x < s := by nlinarith
  have he : 2+t = (1+t)+1 := by omega
  have step : a^(2+t) + s ≤ b^(2+t) := by
    rw [he, pow_succ, pow_succ]
    calc
      a^(1+t)*a + s = s*(a+1) := by simp [s, Nat.mul_add]
      _ ≤ b^(1+t)*b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
  nlinarith

private abbrev compositeWindow (x : ℕ) :=
  (Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
private abbrev exponent (n : ℕ) := n.factorization n.minFac
private abbrev expDiv (n : ℕ) := (exponent n).minFac

private theorem window_rep {x : ℕ} {n : ℕ} (hn : n ∈ compositeWindow x) :
    ∃ a : ℕ, 1 ≤ a ∧ a^(expDiv n) = n ∧ (expDiv n).Prime ∧
      3 ≤ expDiv n ∧ expDiv n ≤ Nat.log 2 (x*(x+1)) := by
  obtain ⟨hi, hp, hc⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
  have he : n.minFac^(exponent n) = n := hp.minFac_pow_factorization_eq
  have hk : 2 ≤ exponent n := by
    by_contra! h
    rcases (show exponent n = 0 ∨ exponent n = 1 by omega) with hz | ho
    · rw [hz, pow_zero] at he
      exact hp.ne_one he.symm
    · rw [ho, pow_one] at he
      exact hc (he ▸ Nat.minFac_prime hp.ne_one)
  have hd : (expDiv n).Prime := Nat.minFac_prime (by omega : exponent n ≠ 1)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd (exponent n)
  let a := n.minFac^t
  have ha : a^(expDiv n) = n := by
    change (n.minFac^t)^(exponent n).minFac = n
    rw [← pow_mul, Nat.mul_comm t, ← ht]
    exact he
  have hodd : expDiv n ≠ 2 := by
    intro h
    rw [h] at ha
    have hxa : x < a := by nlinarith
    nlinarith [Nat.mul_self_le_mul_self (show x+1 ≤ a by omega)]
  refine ⟨a, Nat.one_le_pow _ _ (Nat.minFac_pos _), ha, hd, ?_, ?_⟩
  · have := hd.two_le
    omega
  · apply (Nat.minFac_le (by omega : 0 < exponent n)).trans
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left (Nat.minFac_prime hp.ne_one).two_le _).trans (he.le.trans hu.le)

private theorem expDiv_injective (x : ℕ) : Set.InjOn expDiv (compositeWindow x) := by
  intro n hn m hm same
  obtain ⟨a, ha, en, prime, _, _⟩ := window_rep hn
  obtain ⟨b, hb, em, _, _, _⟩ := window_rep hm
  rw [← same] at em
  have ni := mem_Ioo.mp (mem_filter.mp hn).1
  have mi := mem_Ioo.mp (mem_filter.mp hm).1
  rcases lt_trichotomy a b with h | h | h
  · have := separated ha h prime.two_le (en ▸ ni.1)
    omega
  · exact en.symm.trans ((congrArg (fun z : ℕ => z^(expDiv n)) h).trans em)
  · have := separated hb h prime.two_le (em ▸ mi.1)
    omega

/-- The window contains at most one composite prime power per odd prime
divisor selected from its exponent. The base after regrouping may be composite. -/
theorem composite_prime_power_odd_exponents (x : ℕ) :
    ((Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      ((Icc 3 (Nat.log 2 (x*(x+1)))).filter Nat.Prime).card := by
  apply card_le_card_of_injOn expDiv
  · intro n hn
    obtain ⟨_, _, _, prime, lo, hi⟩ := window_rep hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hi⟩, prime⟩
  · exact expDiv_injective x

/-- Exceeding the odd-exponent budget forces an actual prime in the window. -/
theorem prime_of_power_count (x : ℕ)
    (h : ((Icc 3 (Nat.log 2 (x*(x+1)))).filter Nat.Prime).card <
      ((Ioo (x^2) (x*(x+1))).filter IsPrimePow).card) :
    ∃ p : ℕ, x^2 < p ∧ p < x*(x+1) ∧ p.Prime := by
  by_contra! hnone
  have eq : ((Ioo (x^2) (x*(x+1))).filter IsPrimePow) =
      ((Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) := by
    ext n
    simp only [mem_filter, mem_Ioo]
    exact ⟨fun ⟨hi, hp⟩ => ⟨hi, hp, hnone n hi.1 hi.2⟩, fun ⟨hi, hp, _⟩ => ⟨hi, hp⟩⟩
  rw [eq] at h
  exact (not_lt_of_ge (composite_prime_power_odd_exponents x)) h

open ArithmeticFunction

private theorem weighted_contribution {x n : ℕ} (hn : n ∈ compositeWindow x) :
    vonMangoldt n ≤ Real.log (x*(x+1) : ℕ) / expDiv n := by
  obtain ⟨a, ha, he, prime, _, _⟩ := window_rep hn
  have hi := (mem_Ioo.mp (mem_filter.mp hn).1).2
  have pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hlog := Real.log_le_log (pow_pos pos (expDiv n))
    (by exact_mod_cast (he.le.trans hi.le) :
      (a : ℝ)^(expDiv n) ≤ ((x*(x+1) : ℕ) : ℝ))
  rw [Real.log_pow] at hlog
  have hw : vonMangoldt n ≤ Real.log a := by
    conv_lhs => rw [← he, vonMangoldt_apply_pow prime.ne_zero]
    exact vonMangoldt_le_log
  apply hw.trans
  apply (le_div_iff₀ (by exact_mod_cast prime.pos : (0 : ℝ) < expDiv n)).mpr
  rwa [mul_comm]

/-- With no prime in the open interval, its entire Chebyshev mass comes
from the bounded set of composite powers. -/
theorem prime_of_psi_mass (x : ℕ) (hx : 0 < x)
    (h : (∑ d ∈ (Icc 3 (Nat.log 2 (x*(x+1)))).filter Nat.Prime,
        Real.log (x*(x+1) : ℕ) / d) <
      Chebyshev.psi (x*(x+1)-1 : ℕ) - Chebyshev.psi (x^2 : ℕ)) :
    ∃ p : ℕ, x^2 < p ∧ p < x*(x+1) ∧ p.Prime := by
  by_contra! hnone
  let b := x*(x+1)
  have hlt : x^2 < b := by dsimp [b]; nlinarith
  have split := sum_Ioc_consecutive (fun n => vonMangoldt n) (Nat.zero_le (x^2))
    (show x^2 ≤ b-1 by omega)
  have eq : Ioc (x^2) (b-1) = Ioo (x^2) b := by ext n; simp only [mem_Ioc, mem_Ioo]; omega
  rw [eq] at split
  change _ < Chebyshev.psi (b-1 : ℕ) - Chebyshev.psi (x^2 : ℕ) at h
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  rw [← split, add_sub_cancel_left] at h
  let S := (Ioo (x^2) b).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have reduce : ∑ n ∈ Ioo (x^2) b, vonMangoldt n = ∑ n ∈ S, vonMangoldt n := by
    dsimp [S]
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hn
    have hc := hnone n hl hu
    by_cases hp : IsPrimePow n <;> simp [hp, hc, vonMangoldt_eq_zero_iff.mpr]
  rw [reduce] at h
  let w (d : ℕ) := Real.log b / d
  apply (not_lt_of_ge ?_) h
  calc
      _ ≤ ∑ n ∈ S, w (expDiv n) := sum_le_sum fun _ hn => weighted_contribution hn
      _ = ∑ d ∈ S.image expDiv, w d := (sum_image (expDiv_injective x)).symm
      _ ≤ ∑ d ∈ (Icc 3 (Nat.log 2 b)).filter Nat.Prime, w d := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
          obtain ⟨_, _, _, prime, lo, hi⟩ := window_rep hn
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hi⟩, prime⟩
        · intro d _ _
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))) (Nat.cast_nonneg _)


end Brocard

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2.H2 :=
  Brocard.composite_prime_power_odd_exponents
