import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.HeckeRecurrence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerAlternatingSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.MinimalRecurrence GeneralLinearForms.Proofs₂.HeckeRecurrence

noncomputable def ee (J : ℕ) (e : ℕ → ℂ) (q : ℕ) : ℂ := if q ≤ J then e q else 0
noncomputable def ff (J : ℕ) (e : ℕ → ℂ) (b : ℂ) : ℕ → ℂ
  | 0 => 1
  | q + 1 => ee J e (q + 1) - b * ff J e b q

theorem neg_one_pow_mul_ff_eq_alternating_sum (J : ℕ) (e : ℕ → ℂ) (b : ℂ) (e0 : e 0 = 1) (q : ℕ) (hq : q ≤ J) :
    (-1) ^ q * ff J e b q = ∑ i ∈ Finset.range (q + 1), (-1) ^ i * e i * b ^ (q - i) := by
  induction q with
  | zero => simp [ff, e0]
  | succ q ih =>
    rw [Finset.sum_range_succ, ff, ee, if_pos hq]
    have : ∑ i ∈ Finset.range (q + 1), (-1 : ℂ) ^ i * e i * b ^ (q + 1 - i) = b * ∑ i ∈ Finset.range (q + 1), (-1 : ℂ) ^ i * e i * b ^ (q - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [(by omega : q + 1 - i = (q - i) + 1), pow_succ]; ring
    rw [this, ← ih (by omega)]
    simp only [Nat.sub_self, pow_zero]
    ring

theorem ff_eq_zero_of_alternating_sum_eq_zero (J : ℕ) (e : ℕ → ℂ) (b : ℂ) (e0 : e 0 = 1) (hb : ∑ i ∈ Finset.range (J + 1), (-1) ^ i * e i * b ^ (J - i) = 0)
    (q : ℕ) (hq : J ≤ q) : ff J e b q = 0 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have := neg_one_pow_mul_ff_eq_alternating_sum J e b e0 J le_rfl
    rw [hb] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))
  | succ q hq ih => rw [ff, ih, ee, if_neg (by omega)]; simp

theorem e1_nn {n : ℕ} (j : ℕ) : 0 ≤ e1 n (j : ℤ) := fun a => by
  unfold e1; simp only [Pi.zero_apply]; split_ifs
  · exact Int.natCast_nonneg j
  · exact le_refl _

theorem A_zero' {n : ℕ} {s : (Fin n → ℤ) → ℂ} (P : ∀ l, ¬ (Antitone l ∧ 0 ≤ l) → s l = 0) (z0 : Fin n) (h0 : z0.val = 0) {q : ℕ} (hq : 1 ≤ q) : AA s z0 0 q = 0 := by
  refine Finset.sum_eq_zero fun I hI => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hI
  have c := (Finset.mem_powersetCard.1 h1).2
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < I.card)
  refine P _ fun anti => ?_
  have := anti.1 (Fin.le_def.2 (by omega) : z0 ≤ a)
  simp [e1, ind, ha, h2] at this

theorem main : EigenvectorFromZeros.St_gH := by
  intro n e z e0 z1 hz
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [e0] at hz
    · exact h
  let z0 : Fin n := ⟨0, hn⟩
  have h0 : z0.val = 0 := rfl
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ[X], Q = ∑ q ∈ Finset.range n, monomial (n - 1 - q) ((-1) ^ q * ff n e z q) := ⟨_, rfl⟩
  refine ⟨Q, fun s Pz Pr => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℂ, h = fun i : ℕ => s (e1 n (i : ℤ)) := ⟨_, rfl⟩
  have hA0 : ∀ j, h j = AA s z0 j 0 := fun j => by
    rw [hh]
    simp [GeneralLinearForms.Proofs₂.HeckeRecurrence.AA, Finset.powersetCard_zero, Finset.filter_singleton]
    congr 1
    funext a
    simp [ind]
  have PI : ∀ j q, ee n e (q + 1) * h j = AA s z0 j (q + 1) + AA s z0 (j + 1) q := fun j q => by
    by_cases hq : q + 1 ≤ n
    · rw [← split s z0 h0, hh, ee, if_pos hq]
      exact (Pr _ (e1_anti j) (e1_nn j) (q + 1) hq).symm
    · rw [ee, if_neg hq, A_big s z0 j (by omega), A_big s z0 (j + 1) (by omega)]; simp
  have T0 : ∀ m, ∑ q ∈ Finset.range (m + 1 + 1), (-1) ^ q * ee n e q * h (m + 1 - q) = 0 := fun m => by
    rw [Finset.sum_range_succ']
    have : ∀ q ∈ Finset.range (m + 1), (-1 : ℂ) ^ (q + 1) * ee n e (q + 1) * h (m + 1 - (q + 1)) =
        (-1) ^ (q + 1) * AA s z0 (m + 1 - (q + 1)) (q + 1) - (-1) ^ q * AA s z0 (m + 1 - q) q := fun q hq => by
      have hq' := Finset.mem_range.1 hq
      rw [mul_assoc, PI, (by omega : m + 1 - (q + 1) + 1 = m + 1 - q)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun q => (-1 : ℂ) ^ q * AA s z0 (m + 1 - q) q)]
    simp only [Nat.sub_self, A_zero' Pz z0 h0 (by omega : 1 ≤ m + 1), hA0]
    simp [ee, e0]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, u = fun m => ∑ q ∈ Finset.range (m + 1), (-1) ^ q * ff n e z q * h (m - q) := ⟨_, rfl⟩
  have u0 : u 0 = s 0 := by rw [hu, hh]; simp [ff]; congr 1; funext a; simp [e1]
  have us : ∀ m, u (m + 1) = z * u m := fun m => by
    have t := T0 m
    rw [Finset.sum_range_succ'] at t
    rw [hu]
    simp only
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have ey : ∀ q ∈ Finset.range (m + 1), (-1 : ℂ) ^ (q + 1) * ee n e (q + 1) * h (m + 1 - (q + 1)) =
        (-1) ^ (q + 1) * ff n e z (q + 1) * h (m + 1 - (q + 1)) - z * ((-1) ^ q * ff n e z q * h (m - q)) := fun q _ => by
      rw [ff, Nat.add_sub_add_right]; ring
    rw [Finset.sum_congr rfl ey, Finset.sum_sub_distrib] at t
    have e0' : ee n e 0 = ff n e z 0 := by simp [ee, ff, e0]
    rw [e0'] at t
    linear_combination t
  have up : ∀ m, u m = z ^ m * s 0 := fun m => by
    induction m with
    | zero => simpa using u0
    | succ m ih => rw [us, ih, pow_succ]; ring
  have sQ : ∀ j, auxiliaryTransform Q h j = z ^ (j + (n - 1)) * s 0 := fun j => by
    rw [← up, hu, hQ, shf_finset_sum]
    simp only [shf_monomial]
    have st : ∑ q ∈ Finset.range n, (-1 : ℂ) ^ q * ff n e z q * h (j + (n - 1) - q) = ∑ q ∈ Finset.range (j + (n - 1) + 1), (-1 : ℂ) ^ q * ff n e z q * h (j + (n - 1) - q) :=
      Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun q _ hq => by
        rw [ff_eq_zero_of_alternating_sum_eq_zero n e z e0 hz q (by have := Finset.mem_range.not.1 hq; omega)]; simp
    rw [← st]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := Finset.mem_range.1 hq
    rw [(by omega : j + (n - 1 - q) = j + (n - 1) - q)]
  rw [← hh]
  refine ⟨fun j => ?_, by rw [sQ, Nat.zero_add]⟩
  have : Q * (X - Polynomial.C z) = Q * X ^ 1 + Q * Polynomial.C (-z) := by rw [Polynomial.C_neg]; ring
  rw [this, shf_add_polynomial, shf_mul_X_pow_eq_shf_add, shf_mul_C_eq_mul, sQ, sQ]; ring

end GeneralLinearForms.Proofs₂.WhittakerAlternatingSums
