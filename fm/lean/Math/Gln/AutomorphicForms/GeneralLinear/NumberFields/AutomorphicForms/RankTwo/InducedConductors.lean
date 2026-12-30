import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.CharacterPairs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Conductor

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.B (LFunctionData Analytic)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

variable {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] {Λ : Labels N K}
  [Fintype (Z ⧸ Λ.group)] {X : Nat.Primes → Slices Z} {A : C(Z, ℂ) → LFunctionData}

theorem pos_up (an : Analytic (frob N) X A) : ∃ c : ℝ, ∀ (M : ℕ) (d : Fin M → ℕ) (φ : Fin M → C(Λ.group, ℂ)) (r t : Fin M → ℝ), (∀ i, IsChar (d i) (φ i)) → ∑ i, r i * d i = 0 →
    (∀ u : Λ.group, 0 ≤ ∑ i, r i * (φ i u * exp (-(t i * Z.pos u * I))).re) → ∑ i, r i * Real.log ((A (up Λ (φ i))).C (t i)) ≤ c * ∑ i, |r i| * d i := by
  obtain ⟨c, H⟩ := an.pos
  refine ⟨c * Module.finrank ℚ K, fun M d φ r t h s p => (H M _ _ r t (fun i => up_isChar (h i)) ?_ fun u => ?_).trans_eq ?_⟩
  · simp only [Nat.cast_mul, mul_left_comm (r _), ← Finset.mul_sum, s, mul_zero]
  · have (i : Fin M) := show up Λ (φ i) u = _ from Automorphic.Curve.ind_eq u
    simp only [this, Finset.sum_mul, re_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun g _ => ?_
    unfold Automorphic.Curve.extend
    split_ifs with m
    · simpa [-mul_re, Z.pos_mul, Z.pos_inv] using p ⟨_, m⟩
    · simp
  · simp only [Nat.cast_mul, mul_left_comm |r _|, ← Finset.mul_sum, mul_assoc]

open GeneralLinearForms.B.cond in
theorem s_cond (an : Analytic (frob N) X A) : St_cond Λ A := fun n φ δ hn hφ hδ => by
  obtain ⟨c, H⟩ := pos_up (Λ := Λ) an
  set l := Real.log ((A (up Λ 1)).C 0)
  set J := |2 * c - l|
  set J' := |c * (4 + 2 * δ + 2 * δ⁻¹) + (1 + δ⁻¹) / n * Real.log ((A (up Λ φ)).C 0) - (1 + δ + δ⁻¹) * l|
  refine ⟨Real.exp (n * J + n * n * J'), Real.exp_pos _, fun m ψ t hm hM hψ => ?_⟩
  have h1 : IsChar 1 (1 : C(Λ.group, ℂ)) := Automorphic.isChar_one
  have h2 : IsChar (n * m) (φ * ψ : C(Λ.group, ℂ)) := hφ.mul hψ
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have mM : (m : ℝ) ≤ n := by exact_mod_cast hM
  have nx (u : Λ.group) : ‖ψ u * exp (-(t * Z.pos u * I)) / (m : ℝ)‖ ≤ 1 := by
    simpa [norm_exp, div_le_one m0] using hψ.norm_le u
  have ny u : ‖φ u / (n : ℝ)‖ ≤ 1 := by simpa [div_le_one n0] using hφ.norm_le u
  have p := C_pos (an.ok _ _ (up_isChar hψ)) t
  have a := H 2 ![1, m] ![1, ψ] ![1, -(1 / m)] ![0, t] (fun i => by fin_cases i; exacts [h1, hψ]) (by simp [m0.ne']) fun u => by
    have := (re_le_norm _).trans (nx u)
    rw [div_ofReal_re] at this
    simp [-mul_re]; rwa [inv_mul_eq_div]
  have b := H 4 ![n * m, m, n, 1] ![φ * ψ, ψ, φ, 1] ![1 / (n * m), -((1 + δ) / m), -((1 + δ⁻¹) / n), 1 + δ + δ⁻¹] ![t, t, 0, 0]
    (fun i => by fin_cases i; exacts [h2, hψ, hφ, h1]) (by simp [Fin.sum_univ_four]; field_simp; ring) fun u => by
    have := means (nx u) (ny u) hδ
    rw [div_mul_div_comm, ← ofReal_mul n, div_ofReal_re, div_ofReal_re, div_ofReal_re, ← mul_assoc] at this
    simp only [Fin.sum_univ_four]
    simp [-mul_re]
    convert this using 1; ring
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val, abs_neg, Nat.cast_mul] at a b
  rw [abs_one, abs_of_pos (by positivity)] at a
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)] at b
  have k : 0 ≤ J := abs_nonneg _
  have k' : 0 ≤ J' := abs_nonneg _
  constructor
  · rw [← Real.exp_log p, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have : -Real.log ((A (up Λ ψ)).C t) / m ≤ J := le_trans (by field_simp at a ⊢; push_cast at a; linarith) (le_abs_self _)
    rw [div_le_iff₀ m0] at this
    nlinarith [mul_le_mul_of_nonneg_right mM k, show 0 ≤ n * n * J' by positivity]
  · rw [Real.rpow_def_of_pos p, ← Real.exp_add, ← Real.log_le_iff_le_exp (C_pos (an.ok _ _ (up_isChar h2)) t)]
    have : (Real.log ((A (up Λ (φ * ψ))).C t) - Real.log ((A (up Λ ψ)).C t) * (n * (1 + δ))) / (n * m) ≤ J' := le_trans (by
      convert sub_nonpos.2 b using 0
      rw [← sub_nonpos]; congr! 1; field_simp; ring) (le_abs_self _)
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith [mul_le_mul_of_nonneg_right mM (mul_nonneg n0.le k'), show 0 ≤ n * J by positivity]

end GeneralLinearForms.RankTwo
