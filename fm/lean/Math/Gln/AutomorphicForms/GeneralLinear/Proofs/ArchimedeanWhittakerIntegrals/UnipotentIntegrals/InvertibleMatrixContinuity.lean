import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.DominatedIntegralBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.InverseNormBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.Fubini

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n l : ℕ}

def ka (k' : 𝕜ˣ → ℂ) (e : ℝ) (t : 𝕜) : ℂ := uk k' t * ((md t ^ e : ℝ) : ℂ)

theorem ka0 (k' : 𝕜ˣ → ℂ) (e : ℝ) : ka k' e 0 = 0 := by simp [ka, uk]

theorem md_pos {t : 𝕜} (ht : t ≠ 0) : 0 < md t := by unfold md; exact pow_pos (norm_pos_iff.2 ht) _

theorem continuousOn_twisted_kernel_ne_zero (k' : 𝕜ˣ → ℂ) (hk : Continuous k') (e : ℝ) : ContinuousOn (ka k' e) {t | t ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have cu : Continuous (fun t : {t : 𝕜 | t ≠ 0} => Units.mk0 t.1 t.2) :=
    Units.continuous_iff.2 ⟨continuous_subtype_val, (continuous_subtype_val.inv₀ fun t => t.2)⟩
  have cm : Continuous (fun t : {t : 𝕜 | t ≠ 0} => md t.1) := by
    unfold md; exact continuous_subtype_val.norm.pow _
  have e1 : Set.domRestrict {t : 𝕜 | t ≠ 0} (ka k' e) = fun t => k' (Units.mk0 t.1 t.2) * ((md t.1 ^ e : ℝ) : ℂ) := by
    funext t
    show ka k' e t.1 = _
    unfold ka uk
    rw [dif_neg t.2]
  rw [e1]
  exact (hk.comp cu).mul (continuous_ofReal.comp (cm.rpow_const fun t => Or.inl (md_pos t.2).ne'))

theorem pw1 {m : ℝ} (hm : 0 < m) (M : ℕ) (e : ℝ) : m ^ ((M : ℝ) - e) * m ^ e * (m⁻¹) ^ M = 1 := by
  rw [← Real.rpow_natCast, Real.inv_rpow hm.le, ← Real.rpow_neg hm.le, ← Real.rpow_add hm, ← Real.rpow_add hm]
  have : (M : ℝ) - e + e + -(M : ℝ) = 0 := by ring
  rw [this, Real.rpow_zero]

theorem pw2 {m : ℝ} (hm : 0 < m) (M : ℕ) (e : ℝ) : m ^ (-(M : ℝ) - e) * m ^ e * m ^ M = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hm, ← Real.rpow_add hm]
  have : -(M : ℝ) - e + e + (M : ℝ) = 0 := by ring
  rw [this, Real.rpow_zero]

theorem kab (k' : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k') (e : ℝ) (M : ℕ) : ∃ D, ∀ t, t ≠ 0 → ‖ka k' e t‖ * (max ‖t‖ ‖t‖⁻¹) ^ M ≤ D := by
  obtain ⟨C1, h1⟩ := hk.2 ((M : ℝ) - e)
  obtain ⟨C2, h2⟩ := hk.2 (-(M : ℝ) - e)
  refine ⟨|C1| + |C2|, fun t ht => ?_⟩
  have hm := md_pos ht
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hd : 1 ≤ dd 𝕜 := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.one_le_realDegree₂
  have e1 : ‖ka k' e t‖ = ‖k' (Units.mk0 t ht)‖ * md t ^ e := by
    unfold ka uk
    rw [dif_neg ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)]
  rw [e1]
  have h1' := h1 (Units.mk0 t ht)
  have h2' := h2 (Units.mk0 t ht)
  rw [Units.val_mk0] at h1' h2'
  have hme : 0 ≤ md t ^ e := Real.rpow_nonneg hm.le _
  rcases le_total ‖t‖ 1 with h | h
  · have hx : max ‖t‖ ‖t‖⁻¹ ≤ (md t)⁻¹ := by
      have a1 : md t ≤ ‖t‖ := by
        unfold md
        calc ‖t‖ ^ dd 𝕜 ≤ ‖t‖ ^ 1 := pow_le_pow_of_le_one hn.le h hd
          _ = ‖t‖ := pow_one _
      have a2 : ‖t‖⁻¹ ≤ (md t)⁻¹ := inv_anti₀ hm a1
      have a3 : 1 ≤ ‖t‖⁻¹ := (one_le_inv₀ hn).2 h
      exact max_le (by linarith) a2
    calc ‖k' (Units.mk0 t ht)‖ * md t ^ e * (max ‖t‖ ‖t‖⁻¹) ^ M
        ≤ (|C1| * md t ^ ((M : ℝ) - e)) * md t ^ e * ((md t)⁻¹) ^ M := by
          gcongr
          exact h1'.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (Real.rpow_nonneg hm.le _))
      _ = |C1| * (md t ^ ((M : ℝ) - e) * md t ^ e * ((md t)⁻¹) ^ M) := by ring
      _ = |C1| := by rw [pw1 hm, mul_one]
      _ ≤ _ := by linarith [abs_nonneg C2]
  · have hx : max ‖t‖ ‖t‖⁻¹ ≤ md t := by
      have a1 : ‖t‖ ≤ md t := by
        unfold md
        calc ‖t‖ = ‖t‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖t‖ ^ dd 𝕜 := pow_le_pow_right₀ h hd
      have a3 : ‖t‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
      exact max_le a1 (by linarith)
    calc ‖k' (Units.mk0 t ht)‖ * md t ^ e * (max ‖t‖ ‖t‖⁻¹) ^ M
        ≤ (|C2| * md t ^ (-(M : ℝ) - e)) * md t ^ e * (md t) ^ M := by
          gcongr
          exact h2'.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) (Real.rpow_nonneg hm.le _))
      _ = |C2| * (md t ^ (-(M : ℝ) - e) * md t ^ e * (md t) ^ M) := by ring
      _ = |C2| := by rw [pw2 hm, mul_one]
      _ ≤ _ := by linarith [abs_nonneg C1]

theorem low (A : Mx n 𝕜) (t : 𝕜) (ht : t ≠ 0) (i0 : Fin n) (h1 : ∀ a b, a < b → A a b = 0) (h2 : A i0 i0 = t)
    (h3 : ∀ i, i ≠ i0 → A i i = 1) : IsUnit (of A) ∧ ∏ i, max ‖A i i‖ ‖A i i‖⁻¹ = max ‖t‖ ‖t‖⁻¹ := by
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_of_lowerTriangular (of A) (fun a b hab => h1 a b hab)]
    have : ∏ i, (of A) i i = t := by
      show ∏ i, A i i = t
      rw [Finset.prod_eq_single i0 (fun i _ hi => h3 i hi) (fun h => absurd (Finset.mem_univ _) h), h2]
    rw [this]; exact ht
  · rw [Finset.prod_eq_single i0 (fun i _ hi => by rw [h3 i hi]; simp) (fun h => absurd (Finset.mem_univ _) h), h2]

theorem gm_val (A : Mx n 𝕜) (h : IsUnit (of A)) (a b : Fin n) : (gm A).val a b = A a b := by
  unfold gm; rw [dif_pos h]; rfl

theorem gm_val' (A : Mx n 𝕜) (h : IsUnit (of A)) : (gm A).val = of A := by
  unfold gm; rw [dif_pos h]; rfl

theorem gm_cont {E : Type} [TopologicalSpace E] (A : E → Mx n 𝕜) (hA : Continuous A) (S : Set E) (hS : ∀ p ∈ S, IsUnit (of (A p))) :
    ContinuousOn (fun p => gm (A p)) S := fun p hp =>
  (ContinuousAt.comp (g := gm) (GeneralLinearForms.Proofs₂.L_j35.continuousAt_toUnit (A p) (hS p hp)) hA.continuousAt).continuousWithinAt

end GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
