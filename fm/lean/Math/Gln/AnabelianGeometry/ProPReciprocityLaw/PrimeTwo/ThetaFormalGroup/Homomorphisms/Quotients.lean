import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat firstKind)

variable {ι : ℂ ≃+* ℂ_[2]} {g g' : ℕ} {Ω : Mat g ℂ} {Ω' : Mat g' ℂ} (M : Model ι Ω) (M' : Model ι Ω')
  (φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ)

theorem isUnit_det_periodMatrix₂ : IsUnit M.per.det :=
  isUnit_det_of_left_inverse (B := -(2 * Real.pi * Complex.I : ℂ)⁻¹ • riemannForm ℂ g * (M.perᵀ * riemannForm ℂ g)) <| by
    rw [mul_assoc _ _ M.per, M.frame.legendre, smul_mul_smul_comm, Reduction.Rosati.riemannForm_mul_riemannForm,
      neg_mul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, neg_smul_neg, one_smul]

theorem periodMatrix_mulVec_inv_mulVec (x) : M.per *ᵥ M.per⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_periodMatrix₂ M), one_mulVec]

theorem periods_mulVec_eq_zero {v} : periods Ω *ᵥ v = 0 ↔ ∀ k, (M.per *ᵥ v) (Fin.castAdd g k) = 0 := by
  obtain ⟨A, hA, eq⟩ := M.frame.filtration
  rw [← (mulVec_injective_of_isUnit hA).eq_iff, mulVec_mulVec, ← eq, mulVec_zero]
  exact funext_iff

section
variable {f u w : (Fin (g + g) → ℂ) → ℂ}

theorem quotient_eq_iff (u0 : u 0 ≠ 0) {h} : M.quotient f u = h ↔ h * M.series u = M.series f :=
  eq_comm.trans (MvPowerSeries.eq_mul_inv_iff_mul_eq (by simpa [constantCoeff_series]))

theorem quotient_mul_series (u0 : u 0 ≠ 0) : M.quotient f u * M.series u = M.series f :=
  (quotient_eq_iff M u0).1 rfl

theorem quotient_mul_quotient (u0 : u 0 ≠ 0) : M.quotient f u * M.quotient u w = M.quotient f w := by
  rw [quotient.eq_1 M u, ← mul_assoc, quotient_mul_series M u0, quotient]

theorem quotient_mul_mul (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) (hw : AnalyticAt ℂ w 0) (w0 : w 0 ≠ 0) :
    M.quotient (f * w) (u * w) = M.quotient f u := by
  rw [quotient, M.series_mul hf hw, M.series_mul hu hw, MvPowerSeries.mul_inv_rev, ← mul_assoc,
    mul_assoc (M.series f), MvPowerSeries.mul_inv_cancel _ (by simpa [constantCoeff_series]), mul_one, quotient]

theorem quotient_eq_series (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) (u0 : u 0 ≠ 0) :
    M.quotient f u = M.series fun x => f x / u x := by
  have : frameGerm M.per (fun x => f x / u x) = _ :=
    ((hasTaylor_frameGerm M.per hf).div (hasTaylor_frameGerm M.per hu) (by simpa [append_zero_zero])).tc_eq
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by rwa [constantCoeff_frameGerm])] at this
  simp only [quotient_eq_iff M u0, series, ← map_mul, this]

end

variable {f u : (Fin (g' + g') → ℂ) → ℂ}

theorem analyticAt_pullback (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun x => f (φ.map Int.cast *ᵥ x)) 0 :=
  hf.comp_of_eq (analyticAt_mulVec _ _) (mulVec_zero _)

theorem exists_subst_series : ∃ ψ : Fin g' → MvPowerSeries (Fin g) ℂ_[2], HasSubst ψ ∧
    ∀ f, AnalyticAt ℂ f 0 → (∀ v, periods Ω' *ᵥ v = 0 → ∀ x, f (x + v) = f x) →
      subst ψ (M'.series f) = M.series fun x => f (φ.map Int.cast *ᵥ x) := by
  let z (k : Fin g') (x : Fin (g + g) → ℂ) := (M'.per *ᵥ φ.map Int.cast *ᵥ x) (Fin.castAdd g' k)
  have hz : HasSubst fun k => M.series (z k) := hasSubst_of_constantCoeff_zero (by simp [constantCoeff_series, z])
  have hz' : HasSubst fun k => frameGerm M.per (z k) :=
    hasSubst_of_constantCoeff_zero (by simp [constantCoeff_frameGerm, z])
  have tangent := M'.isNormalised.isTangent
  refine ⟨_, tangent.hasSubst.comp hz, fun f hf flat => ?_⟩
  have chain : frameGerm M.per (fun x => f (φ.map Int.cast *ᵥ x)) =
      subst (fun k => frameGerm M.per (z k)) (frameGerm M'.per f) := by
    refine (((hasTaylor_frameGerm M'.per hf).comp (fun k => hasTaylor_frameGerm M.per (f := z k)
      (analyticAt_pullback φ (analyticAt_pi_iff.1 (analyticAt_mulVec M'.per 0) _)))
        (by ext; simp [z, append_zero_zero])).congr (.of_forall fun y => ?_)).tc_eq
    refine (flat _ ((periods_mulVec_eq_zero M').2 fun k => ?_) _).symm.trans (congrArg f (add_sub_cancel ..))
    rw [mulVec_sub, periodMatrix_mulVec_inv_mulVec, Pi.sub_apply, Fin.append_left]
    exact sub_self _
  rw [← ProP.Comparison.Model.substAlgHom_subst tangent.hasSubst hz, series.eq_1 M', tangent.subst_expand,
    substAlgHom_apply, series.eq_1 M fun x => f _, chain, map_subst hz']
  exact (ProP.Comparison.Model.substAlgHom_subst (hz'.map _) _ _).symm

def IsHorizontal (Ω : Mat g ℂ) (B : Mat (g + g) ℤ) (f : (Fin (g + g) → ℂ) → ℂ) : Prop :=
  ∀ v, periods Ω *ᵥ v = 0 → ∀ x, f (x + v) = cocycle B v x * f x

theorem subst_quotient {B} (hf : AnalyticAt ℂ f 0) (hf' : IsHorizontal Ω' B f) (hu : u ∈ thetaFunctions Ω' B)
    (u0 : u 0 ≠ 0) : subst (M.mapSeries M' φ) (M'.quotient f u) =
      M.quotient (fun x => f (φ.map Int.cast *ᵥ x)) fun x => u (φ.map Int.cast *ᵥ x) := by
  obtain ⟨ψ, hψ, eq⟩ := exists_subst_series M M' φ
  have key {B f u} (hf : AnalyticAt ℂ f 0) (hf' : IsHorizontal Ω' B f) (hu : u ∈ thetaFunctions Ω' B)
      (u0 : u 0 ≠ 0) : subst ψ (M'.quotient f u) =
        M.quotient (fun x => f (φ.map Int.cast *ᵥ x)) fun x => u (φ.map Int.cast *ᵥ x) := by
    rw [quotient_eq_series M' hf (hu.1 0) u0,
      quotient_eq_series M (analyticAt_pullback φ hf) (analyticAt_pullback φ (hu.1 0)) (by simpa)]
    exact eq _ (hf.fun_div (hu.1 0) u0) fun v hv x => by
      rw [hf' v hv, hu.2.1 v hv, mul_div_mul_left _ _ (cocycle_ne_zero _ _ _)]
  obtain rfl : ψ = M.mapSeries M' φ := funext fun a => by
    rw [mapSeries, ← key ((M'.form_mem _).1 0) (M'.form_mem _).2.1 (M'.form_mem none) (by simp [form_origin]),
      quotient_form, subst_X hψ]
  exact key hf hf' hu u0

theorem constantCoeff_mapSeries (a) : constantCoeff (M.mapSeries M' φ a) = 0 := by
  simp [mapSeries, constantCoeff_quotient, form_origin]

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
