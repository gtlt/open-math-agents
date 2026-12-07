import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2
import Mathlib

/-! # Counting and weighting composite prime powers above a square -/

open Finset

namespace Brocard


/-- At most one integral kth power can enter this interval when k ≥ 3. -/
theorem next_power_past_short_square_gap {p g a b k : ℕ}
    (hg : g^3 ≤ p) (ha : 1 ≤ a) (hab : a < b) (hk : 3 ≤ k)
    (hlo : p^2 < a^k) : (p+g)^2 ≤ b^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  let t := a^(1+j)
  have he : a^(3+j) = a^2*t := by
    rw [show 3+j = 2+(1+j) by omega, pow_add]
  have hcube : a^(3+j) ≤ t^3 := by
    dsimp [t]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha (by omega)
  have hg6 : (g^2)^3 ≤ p^2 := by
    calc
      _ = (g^3)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hg 2
  have hgt : g^2 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    omega
  have hpg : p*g ≤ a*t := by
    have hprod := Nat.mul_le_mul (hlo.le.trans he.le) hgt
    by_contra! h
    have bad := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith only [hprod, bad]
  have hend : b^(3+j) = b^2 * b^(1+j) := by
    rw [show 3+j = 2+(1+j) by omega, pow_add]
  have hs : (a+1)^2 * t ≤ b^2 * b^(1+j) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hab 2) (Nat.pow_le_pow_left hab.le _)
  rw [hend]
  apply le_trans _ hs
  rw [he] at hlo
  nlinarith only [hlo, hpg, hgt]

private theorem short_gap_exponent {p g n : ℕ}
    (consec : ∀ r : ℕ, p < r → r < p+g → ¬r.Prime)
    (hi : n ∈ Ioo (p^2) ((p+g)^2))
    (hp : IsPrimePow n) (hc : ¬n.Prime) :
    3 ≤ n.factorization n.minFac := by
  have he := hp.minFac_pow_factorization_eq
  have prime := Nat.minFac_prime hp.ne_one
  obtain ⟨lo,up⟩ := mem_Ioo.mp hi
  by_contra! h
  interval_cases n.factorization n.minFac
  · rw [pow_zero] at he
    exact hp.ne_one he.symm
  · rw [pow_one] at he
    exact hc (he ▸ prime)
  · exact consec n.minFac (by nlinarith) (by nlinarith) prime

private def reducedExponent (k : ℕ) :=
  if 4 ∣ k then 4 else (if 2 ∣ k then k/2 else k).minFac

private theorem reducedExponent_spec {k : ℕ} (hk : 3 ≤ k) :
    reducedExponent k ∣ k ∧ 3 ≤ reducedExponent k ∧
      (reducedExponent k = 4 ∨ (reducedExponent k).Prime) := by
  by_cases h4 : 4 ∣ k
  · simp [reducedExponent, h4]
  by_cases h2 : 2 ∣ k
  · let t := k/2
    have ht : 2 ≤ t := by dsimp [t]; omega
    have he : k = 2*t := by dsimp [t]; omega
    have prime := Nat.minFac_prime (by omega : t ≠ 1)
    have dvd := Nat.minFac_dvd t
    have odd : t.minFac ≠ 2 := by
      intro h
      rw [h] at dvd
      omega
    simp only [reducedExponent, if_neg h4, if_pos h2]
    exact ⟨dvd.trans ⟨2, by omega⟩, by change 3 ≤ t.minFac; have := prime.two_le; omega, Or.inr prime⟩
  · have prime := Nat.minFac_prime (by omega : k ≠ 1)
    have dvd := Nat.minFac_dvd k
    have odd : k.minFac ≠ 2 := by intro h; rw [h] at dvd; contradiction
    simp only [reducedExponent, if_neg h4, if_neg h2]
    exact ⟨dvd, by have := prime.two_le; omega, Or.inr prime⟩

/-- All composite powers in the short interval inject into a budget
of odd prime exponents and the single exceptional exponent four. -/
theorem short_gap_reduced_bound (p g : ℕ) (hg : g^3 ≤ p)
    (consec : ∀ r : ℕ, p < r → r < p+g → ¬r.Prime) :
    ((Ioo (p^2) ((p+g)^2)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)).card ≤
      ((Icc 3 (Nat.log 2 ((p+g)^2))).filter (fun d => d = 4 ∨ d.Prime)).card := by
  let S := (Ioo (p^2) ((p+g)^2)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  let k (n : ℕ) := n.factorization n.minFac
  let d (n : ℕ) := reducedExponent (k n)
  have rep {n : ℕ} (hn : n ∈ S) :
      ∃ a : ℕ, 1 ≤ a ∧ a^(d n) = n ∧ 3 ≤ d n ∧
        d n ≤ Nat.log 2 ((p+g)^2) ∧ (d n = 4 ∨ (d n).Prime) := by
    obtain ⟨hi,hp,hc⟩ := mem_filter.mp hn
    have he : n.minFac^(k n) = n := hp.minFac_pow_factorization_eq
    have hk : 3 ≤ k n := short_gap_exponent consec hi hp hc
    obtain ⟨dvd,lo,kind⟩ := reducedExponent_spec hk
    obtain ⟨t,ht⟩ := dvd
    refine ⟨n.minFac^t, Nat.one_le_pow _ _ (Nat.minFac_pos _), ?_, lo, ?_,kind⟩
    · rw [← pow_mul, Nat.mul_comm t]
      exact (congrArg (fun e : ℕ => n.minFac^e) ht.symm).trans he
    · apply (Nat.le_of_dvd (by omega : 0 < k n) ⟨t,ht⟩).trans
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left (Nat.minFac_prime hp.ne_one).two_le _).trans
        (he.le.trans (mem_Ioo.mp hi).2.le)
  apply card_le_card_of_injOn d
  · intro n hn
    obtain ⟨_,_,_,lo,hi,kind⟩ := rep hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,kind⟩
  · intro n hn m hm same
    obtain ⟨a,ha,en,hk,_,_⟩ := rep hn
    obtain ⟨b,hb,em,_,_,_⟩ := rep hm
    rw [← same] at em
    obtain ⟨nl,nu⟩ := mem_Ioo.mp (mem_filter.mp hn).1
    obtain ⟨ml,mu⟩ := mem_Ioo.mp (mem_filter.mp hm).1
    rcases lt_trichotomy a b with h | h | h
    · have := next_power_past_short_square_gap hg ha h hk (show p^2 < a^(d n) by rw [en]; exact nl)
      omega
    · exact en.symm.trans ((congrArg (fun z : ℕ => z^(d n)) h).trans em)
    · have := next_power_past_short_square_gap hg hb h hk (show p^2 < b^(d n) by rw [em]; exact ml)
      omega

/-- Li's short-window remainder is contained in the range of the spacing lemma. -/
theorem cube_gap_of_short_window {p g : ℕ} (hg : 2 ≤ g)
    (small : (((p+g)^2-p^2)^25) < (p+g)^26) : g^3 ≤ p := by
  let q := p+g
  have he : (p+g)^2-p^2 = (p+g)*g + p*g := by
    apply Nat.sub_eq_of_eq_add
    ring
  have hpow := Nat.pow_le_pow_left (show q*g ≤ (p+g)^2-p^2 by rw [he]; dsimp [q]; omega) 25
  have hsmall : q^25 * g^25 < q^25 * q := by
    rw [← mul_pow, ← pow_succ]
    exact hpow.trans_lt small
  have hgq : g^25 < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ h)) hsmall
  have hfour : g^4 ≤ g^25 := Nat.pow_le_pow_right (by omega) (by decide)
  have hc : g ≤ g^3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ g) (by decide : 1 ≤ 3)
  have hd : 2*g^3 ≤ g^4 := by
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left (g^3) hg]
  dsimp [q] at hgq
  omega

/-- A direct short-gap Brocard criterion counting powers throughout (p²,q²). -/
theorem four_primes_of_short_gap_power_count (p g : ℕ) (hg : g^3 ≤ p)
    (consec : ∀ r : ℕ, p < r → r < p+g → ¬r.Prime)
    (many : ((Icc 3 (Nat.log 2 ((p+g)^2))).filter (fun d => d = 4 ∨ d.Prime)).card + 4 ≤
      ((Ioo (p^2) ((p+g)^2)).filter IsPrimePow).card) :
    4 ≤ ((Ioo (p^2) ((p+g)^2)).filter Nat.Prime).card := by
  let W := Ioo (p^2) ((p+g)^2)
  have partition := card_filter_add_card_filter_not (s := W.filter IsPrimePow) Nat.Prime
  have comp : ((W.filter IsPrimePow).filter (fun n => ¬n.Prime)) =
      W.filter (fun n => IsPrimePow n ∧ ¬n.Prime) := by
    simp [filter_filter]
  have sub : (W.filter IsPrimePow).filter Nat.Prime ⊆ W.filter Nat.Prime := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hp⟩
  rw [comp] at partition
  have bound := short_gap_reduced_bound p g hg consec
  have le := card_le_card sub
  dsimp [W] at partition le
  omega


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
  obtain ⟨a, ha, en, _, hk, _⟩ := window_rep hn
  obtain ⟨b, hb, em, _, _, _⟩ := window_rep hm
  rw [← same] at em
  have ni := mem_Ioo.mp (mem_filter.mp hn).1
  have mi := mem_Ioo.mp (mem_filter.mp hm).1
  have hunit : 1^3 ≤ x := by nlinarith [ni.1, ni.2]
  have hmid : x*(x+1) ≤ (x+1)^2 := by nlinarith
  rcases lt_trichotomy a b with h | h | h
  · have := next_power_past_short_square_gap hunit ha h hk (show x^2 < a^(expDiv n) by rw [en]; exact ni.1)
    omega
  · exact en.symm.trans ((congrArg (fun z : ℕ => z^(expDiv n)) h).trans em)
  · have := next_power_past_short_square_gap hunit hb h hk (show x^2 < b^(expDiv n) by rw [em]; exact mi.1)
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



private abbrev oddBudget (L : ℕ) := (Icc 3 L).filter Nat.Prime

private theorem oddBudget_mono {u v : ℕ} (h : u ≤ v) : oddBudget u ⊆ oddBudget v := by
  intro d hd
  obtain ⟨hi,hp⟩ := mem_filter.mp hd
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,up.trans h⟩,hp⟩

/-- Two consecutive upper windows share a single composite-power budget.
There is no need to assume a prime in the lower Oppermann windows. -/
theorem four_primes_of_adjacent_upper_counts (p : ℕ) (hp : 64 ≤ p)
    (consec : ∀ r : ℕ, p < r → r < p+2 → ¬r.Prime)
    (counts : ∀ m ∈ Icc p (p+1), (oddBudget (Nat.log 2 (m*(m+1)))).card <
        ((Ioo (m^2) (m*(m+1))).filter IsPrimePow).card) :
    4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  let L := Nat.log 2 (p*(p+1))
  let U := Nat.log 2 ((p+2)^2)
  let A := (Ioo (p^2) (p*(p+1))).filter IsPrimePow
  let B := (Ioo ((p+1)^2) ((p+1)*(p+1+1))).filter IsPrimePow
  let W := (Ioo (p^2) ((p+2)^2)).filter IsPrimePow
  have hL : 11 ≤ L := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (by decide : 2^11 ≤ 64*65).trans (Nat.mul_le_mul hp (by omega))
  have four : 4 ≤ (oddBudget L).card :=
    (by decide : 4 ≤ (oddBudget 11).card).trans (card_le_card (oddBudget_mono hL))
  have hU : U ≤ L+1 := by
    have hu : (p+2)^2 ≤ p*(p+1)*2 := by nlinarith
    simpa [U, L, Nat.log_mul_base (by decide : 1 < 2) (by positivity : p*(p+1) ≠ 0)]
      using Nat.log_mono_right (b := 2) hu
  have subexp : (Icc 3 U).filter (fun d => d = 4 ∨ d.Prime) ⊆
      insert 4 (insert (L+1) (oddBudget L)) := by
    intro d hd
    obtain ⟨hi,rfl | prime⟩ := mem_filter.mp hd
    · simp
    · obtain ⟨lo,up⟩ := mem_Icc.mp hi
      by_cases last : d = L+1
      · simp [last]
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,prime⟩))
  have budget := (card_le_card subexp).trans (card_insert_le _ _)
  have plus := card_insert_le (L+1) (oddBudget L)
  have ha : (oddBudget L).card < A.card := counts p (by simp)
  have hb : (oddBudget L).card < B.card := by
    apply lt_of_le_of_lt _ (counts (p+1) (by simp))
    exact card_le_card (oddBudget_mono (Nat.log_mono_right (by nlinarith)))
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro r hr hs
    have := (mem_Ioo.mp (mem_filter.mp hr).1).2
    have := (mem_Ioo.mp (mem_filter.mp hs).1).1
    nlinarith
  have inc : A ∪ B ⊆ W := by
    intro r hr
    rcases mem_union.mp hr with h | h
    · obtain ⟨hi,hpow⟩ := mem_filter.mp h
      obtain ⟨lo,up⟩ := mem_Ioo.mp hi
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,by nlinarith⟩,hpow⟩
    · obtain ⟨hi,hpow⟩ := mem_filter.mp h
      obtain ⟨lo,up⟩ := mem_Ioo.mp hi
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by nlinarith,by nlinarith⟩,hpow⟩
  have total := card_le_card inc
  rw [card_union_of_disjoint ab] at total
  apply four_primes_of_short_gap_power_count p 2 (by omega) consec
  change ((Icc 3 U).filter (fun d => d = 4 ∨ d.Prime)).card + 4 ≤ W.card
  omega

private theorem count_four_witnesses {p a b c d : ℕ}
    (order : p^2 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < (p+2)^2)
    (pr : a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime) :
    4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {a,b,c,d}
  obtain ⟨hl,hab,hbc,hcd,hu⟩ := order
  have card : S.card = 4 := by
    simp [S,ne_of_lt hab,ne_of_lt (hab.trans hbc),ne_of_lt ((hab.trans hbc).trans hcd),
      ne_of_lt hbc,ne_of_lt (hbc.trans hcd),ne_of_lt hcd]
  rw [← card]
  apply card_le_card
  intro r hr
  simp only [S, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> apply mem_filter.mpr <;>
    constructor <;> first | exact mem_Ioo.mpr ⟨by omega,by omega⟩ | tauto

private theorem small_prime_square_windows (p : ℕ) (lo : 3 ≤ p) (hi : p < 64)
    (prime : p.Prime) : 4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  interval_cases p <;> norm_num at prime
  · exact count_four_witnesses (a := 11) (b := 13) (c := 17) (d := 19) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 29) (b := 31) (c := 37) (d := 41) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 53) (b := 59) (c := 61) (d := 67) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 127) (b := 131) (c := 137) (d := 139) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 173) (b := 179) (c := 181) (d := 191) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 293) (b := 307) (c := 311) (d := 313) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 367) (b := 373) (c := 379) (d := 383) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 541) (b := 547) (c := 557) (d := 563) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 853) (b := 857) (c := 859) (d := 863) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 967) (b := 971) (c := 977) (d := 983) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 1373) (b := 1381) (c := 1399) (d := 1409) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 1693) (b := 1697) (c := 1699) (d := 1709) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 1861) (b := 1867) (c := 1871) (d := 1873) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 2213) (b := 2221) (c := 2237) (d := 2239) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 2819) (b := 2833) (c := 2837) (d := 2843) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 3491) (b := 3499) (c := 3511) (d := 3517) (by decide) (by norm_num)
  · exact count_four_witnesses (a := 3727) (b := 3733) (c := 3739) (d := 3761) (by decide) (by norm_num)

private theorem four_primes_for_index (n : ℕ) (hn : 1 ≤ n)
    (many : let p := Nat.nth Nat.Prime n
      64 ≤ p → ∀ m ∈ Icc p (p+1), (oddBudget (Nat.log 2 (m*(m+1)))).card <
        ((Ioo (m^2) (m*(m+1))).filter IsPrimePow).card) :
    4 ≤ ((Ioo ((Nat.nth Nat.Prime n)^2) ((Nat.nth Nat.Prime (n+1))^2)).filter Nat.Prime).card := by
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  have hnp : n+2 ≤ p := Nat.add_two_le_nth_prime n
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have pp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have qp : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := qp.odd_of_ne_two (by omega)
  have two : p+2 ≤ q := by omega
  have first : 4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
    by_cases large : 64 ≤ p
    · apply four_primes_of_adjacent_upper_counts p large
      · intro r lo hi prime
        exact (not_le_of_gt lo) (Nat.le_nth_of_lt_nth_succ (hi.trans_le two) prime)
      · intro m hm
        exact many large m hm
    · exact small_prime_square_windows p (by omega) (by omega) pp
  apply first.trans (card_le_card ?_)
  intro r hr
  obtain ⟨hi,pr⟩ := mem_filter.mp hr
  obtain ⟨lo,up⟩ := mem_Ioo.mp hi
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,up.trans_le (Nat.pow_le_pow_left two 2)⟩,pr⟩

/-- The remaining analytic hypothesis of the reduction implies eventual Brocard. -/
theorem eventual_brocard_of_upper_power_counts
    (many : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2.H1) :
    type_of% @brocard_conjecture.ferreira_large_n := by
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp many
  filter_upwards [Filter.eventually_ge_atTop (max 1 X)] with n hn
  apply four_primes_for_index n (by omega)
  dsimp only
  intro _ m hm
  have := (mem_Icc.mp hm).1
  have := Nat.add_two_le_nth_prime n
  exact hX m (by omega)

/-- For full Brocard the count bound is only needed at p and p+1 for
prime p ≥ 64. The smaller prime endpoints have explicit prime witnesses. -/
theorem brocard_of_upper_power_counts_from_64
    (many : ∀ p : ℕ, p.Prime → 64 ≤ p → ∀ m ∈ Icc p (p+1),
      ((Icc 3 (Nat.log 2 (m*(m+1)))).filter Nat.Prime).card <
        ((Ioo (m^2) (m*(m+1))).filter IsPrimePow).card) :
    type_of% @brocard_conjecture := by
  intro n hn
  exact four_primes_for_index n hn (many _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _))

end Brocard

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2.H2 :=
  Brocard.composite_prime_power_odd_exponents
