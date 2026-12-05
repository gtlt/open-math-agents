import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2
import Mathlib

/-! # Spacing of composite prime powers above a square -/

open Finset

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

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2.H2 := by
  intro x
  let S := (Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  let k (n : ℕ) := n.factorization n.minFac
  have facts {n : ℕ} (hn : n ∈ S) :
      n.minFac^(k n) = n ∧ 2 ≤ k n ∧ k n ≤ Nat.log 2 (x*(x+1)) := by
    obtain ⟨hi, hp, hc⟩ := mem_filter.mp hn
    have he := hp.minFac_pow_factorization_eq
    change n.minFac^(k n) = n at he
    have prime := Nat.minFac_prime hp.ne_one
    refine ⟨he, ?_, Nat.le_log_of_pow_le (by decide) ?_⟩
    · by_contra! h
      rcases (show k n = 0 ∨ k n = 1 by omega) with hz | ho
      · rw [hz, pow_zero] at he
        exact hp.ne_one he.symm
      · rw [ho, pow_one] at he
        exact hc (he ▸ prime)
    · exact (Nat.pow_le_pow_left prime.two_le _).trans (he.le.trans (mem_Ioo.mp hi).2.le)
  have bound : S.card ≤ (Icc 1 (Nat.log 2 (x*(x+1)))).card := by
    apply card_le_card_of_injOn k
    · intro n hn
      exact mem_Icc.mpr ⟨by have := (facts hn).2.1; omega, (facts hn).2.2⟩
    · intro n hn m hm same
      obtain ⟨en, kn, _⟩ := facts hn
      obtain ⟨em, _, _⟩ := facts hm
      rw [← same] at em
      have ni := mem_Ioo.mp (mem_filter.mp hn).1
      have mi := mem_Ioo.mp (mem_filter.mp hm).1
      rcases lt_trichotomy n.minFac m.minFac with h | h | h
      · have := separated (Nat.minFac_pos _) h kn (en ▸ ni.1)
        omega
      · exact en.symm.trans ((congrArg (fun a : ℕ => a^(k n)) h).trans em)
      · have := separated (Nat.minFac_pos _) h kn (em ▸ mi.1)
        omega
  simpa [S] using bound
