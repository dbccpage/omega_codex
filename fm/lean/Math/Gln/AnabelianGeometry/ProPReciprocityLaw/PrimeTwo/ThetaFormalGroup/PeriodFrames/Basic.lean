import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat firstKind)
open Reduction (dotProduct_riemannForm_mulVec)

variable {g k : ℕ} {Ω : Mat g ℂ} {per : Mat (g + g) ℂ} {B : Mat (g + g) ℤ} {f : (Fin (g + g) → ℂ) → ℂ}

theorem append_add (z w z' w' : Fin g → ℂ) : Fin.append (z + z') (w + w') = Fin.append z w + Fin.append z' w' :=
  funext <| Fin.addCases (by simp) (by simp [-Fin.natAdd_eq_addNat])

theorem append_smul (t : ℂ) (z w : Fin g → ℂ) : Fin.append (t • z) (t • w) = t • Fin.append z w :=
  funext <| Fin.addCases (by simp) (by simp [-Fin.natAdd_eq_addNat])

theorem riemannForm_append (z w z' w' : Fin g → ℂ) :
    Fin.append z w ⬝ᵥ riemannForm ℂ g *ᵥ Fin.append z' w' = z ⬝ᵥ w' - w ⬝ᵥ z' := by
  rw [dotProduct_riemannForm_mulVec]
  simp only [Fin.append_left, Fin.append_right, dotProduct, Finset.sum_sub_distrib]

theorem hasDerivAt_line {d : ℕ} {f : (Fin d → ℂ) → ℂ} {x} (hf : AnalyticAt ℂ f x) (v) :
    HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) 0 :=
  hf.differentiableAt.hasFDerivAt.hasLineDerivAt v

theorem fderiv_horizontal (hf : f ∈ thetaFunctions Ω B) {v} (hv : periods Ω *ᵥ v = 0) (x) :
    fderiv ℂ f x v = Real.pi * Complex.I * (v ⬝ᵥ B.map Int.cast *ᵥ x) * f x := by
  refine (hasDerivAt_line (hf.1 x) v).unique ?_
  have e (t : ℂ) := hf.2.1 (t • v) (by rw [mulVec_smul, hv, smul_zero]) x
  simpa [e, cocycle] using (((hasDerivAt_mul_const (x := 0) (v ⬝ᵥ B.map Int.cast *ᵥ x)).const_mul
    (Real.pi * Complex.I)).cexp.mul_const (f x))

theorem analyticAt_restrict (per : Mat (g + g) ℂ) {z : Fin g → ℂ} (hf : AnalyticAt ℂ f (per⁻¹ *ᵥ Fin.append z 0)) :
    AnalyticAt ℂ (fun z : Fin g → ℂ => f (per⁻¹ *ᵥ Fin.append z 0)) z :=
  hf.comp_of_eq ((analyticAt_mulVec _ _).comp (analyticAt_append_zero z)) rfl

theorem fderiv_restrict (per : Mat (g + g) ℂ) {z : Fin g → ℂ} (hf : AnalyticAt ℂ f (per⁻¹ *ᵥ Fin.append z 0)) (z') :
    fderiv ℂ (fun z : Fin g → ℂ => f (per⁻¹ *ᵥ Fin.append z 0)) z z' =
      fderiv ℂ f (per⁻¹ *ᵥ Fin.append z 0) (per⁻¹ *ᵥ Fin.append z' 0) :=
  (hasDerivAt_line (analyticAt_restrict per hf) z').unique <| by
    simpa only [← mulVec_smul, ← mulVec_add, ← append_smul, ← append_add, smul_zero, add_zero] using
      hasDerivAt_line hf (per⁻¹ *ᵥ Fin.append z' 0)

theorem constantCoeff_pderiv_frameGerm (per : Mat (g + g) ℂ) (hf : AnalyticAt ℂ f 0) (a : Fin g) :
    constantCoeff (pderiv a (frameGerm per f)) = fderiv ℂ f 0 (per⁻¹ *ᵥ Fin.append (Pi.single a 1) 0) := by
  rw [((hasTaylor_frameGerm per hf).hasTaylor_pderiv a).constantCoeff_eq, MumfordTateTateForms.partialDerivAt, fderiv_restrict] <;>
    simp [append_zero_zero, hf]

variable (Ω per) in
structure IsFrame : Prop where
  legendre : perᵀ * riemannForm ℂ g * per = (2 * Real.pi * Complex.I : ℂ) • riemannForm ℂ g
  filtration : ∃ A : Mat g ℂ, IsUnit A ∧ firstKind per = A * periods Ω

theorem isFrame {ι : ℂ ≃+* ℂ_[2]} (M : Model ι Ω) : IsFrame Ω M.per := ⟨M.frame.legendre, M.frame.filtration⟩

theorem legendre_iff : perᵀ * riemannForm ℂ g * per = (2 * Real.pi * Complex.I : ℂ) • riemannForm ℂ g ↔
    ∀ x y, per *ᵥ x ⬝ᵥ riemannForm ℂ g *ᵥ per *ᵥ y = 2 * Real.pi * Complex.I * (x ⬝ᵥ riemannForm ℂ g *ᵥ y) := by
  rw [← toBilin'.injective.eq_iff, ← toBilin'_comp, LinearMap.BilinForm.ext_iff]
  simp [toBilin'_apply']

namespace IsFrame
variable (h : IsFrame Ω per)
include h

theorem isUnit_det : IsUnit per.det :=
  isUnit_det_of_left_inverse (B := -(2 * Real.pi * Complex.I : ℂ)⁻¹ • riemannForm ℂ g * (perᵀ * riemannForm ℂ g)) <| by
    rw [Matrix.mul_assoc, h.legendre, smul_mul_smul_comm, Reduction.Rosati.riemannForm_mul_riemannForm, neg_mul,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, neg_smul_neg, one_smul]

theorem mulVec_inv_mulVec (x) : per *ᵥ per⁻¹ *ᵥ x = x := by simp [mul_nonsing_inv _ h.isUnit_det]

theorem inv_mulVec_mulVec (x) : per⁻¹ *ᵥ per *ᵥ x = x := by simp [nonsing_inv_mul _ h.isUnit_det]

theorem exists_eq (x) : ∃ z w : Fin g → ℂ, per⁻¹ *ᵥ Fin.append z w = x :=
  ⟨_, _, (congrArg _ Fin.append_castAdd_natAdd).trans (h.inv_mulVec_mulVec x)⟩

theorem firstKind_mulVec (z w : Fin g → ℂ) : firstKind per *ᵥ per⁻¹ *ᵥ Fin.append z w = z :=
  funext fun a => (congrFun (h.mulVec_inv_mulVec _) (Fin.castAdd g a)).trans (Fin.append_left ..)

theorem periods_eq_zero_iff (z w : Fin g → ℂ) : periods Ω *ᵥ per⁻¹ *ᵥ Fin.append z w = 0 ↔ z = 0 := by
  obtain ⟨A, hA, e⟩ := h.filtration
  rw [← (mulVec_injective_of_isUnit hA).eq_iff, mulVec_mulVec, ← e, h.firstKind_mulVec, mulVec_zero]

theorem periods_eq_zero (w : Fin g → ℂ) : periods Ω *ᵥ per⁻¹ *ᵥ Fin.append 0 w = 0 :=
  (h.periods_eq_zero_iff 0 w).2 rfl

theorem riemannForm_eq_legendre_relation (z w z' w' : Fin g → ℂ) :
    Real.pi * Complex.I * (per⁻¹ *ᵥ Fin.append z w ⬝ᵥ riemannForm ℂ g *ᵥ per⁻¹ *ᵥ Fin.append z' w') =
      (z ⬝ᵥ w' - w ⬝ᵥ z') / 2 := by
  have e := legendre_iff.1 h.legendre (per⁻¹ *ᵥ Fin.append z w) (per⁻¹ *ᵥ Fin.append z' w')
  rw [h.mulVec_inv_mulVec, h.mulVec_inv_mulVec, riemannForm_append] at e
  linear_combination -e / 2

theorem apply_eq_cocycle_mul (hf : f ∈ thetaFunctions Ω B) (z w : Fin g → ℂ) : f (per⁻¹ *ᵥ Fin.append z w) =
    cocycle B (per⁻¹ *ᵥ Fin.append 0 w) (per⁻¹ *ᵥ Fin.append z 0) * f (per⁻¹ *ᵥ Fin.append z 0) := by
  rw [← hf.2.1 _ (h.periods_eq_zero w), ← mulVec_add, ← append_add, add_zero, zero_add]

theorem apply_eq (hf : f ∈ ofDegree Ω k) (z w : Fin g → ℂ) :
    f (per⁻¹ *ᵥ Fin.append z w) = Complex.exp (-(k * (w ⬝ᵥ z) / 2)) * f (per⁻¹ *ᵥ Fin.append z 0) := by
  rw [h.apply_eq_cocycle_mul hf]
  congr 1
  clear hf
  induction k with
  | zero => simp [cocycle]
  | succ k ih =>
    rw [succ_nsmul, cocycle_add, ih, cocycle_riemannForm, h.riemannForm_eq_legendre_relation, ← Complex.exp_add, zero_dotProduct]
    congr 1
    push_cast
    ring

theorem fderiv_eq (hf : f ∈ ofDegree Ω k) (z w z' w' : Fin g → ℂ) :
    fderiv ℂ f (per⁻¹ *ᵥ Fin.append z w) (per⁻¹ *ᵥ Fin.append z' w') = Complex.exp (-(k * (w ⬝ᵥ z) / 2)) *
      (fderiv ℂ (fun z : Fin g → ℂ => f (per⁻¹ *ᵥ Fin.append z 0)) z z' -
        k * (w' ⬝ᵥ z + w ⬝ᵥ z') / 2 * f (per⁻¹ *ᵥ Fin.append z 0)) := by
  refine (hasDerivAt_line (hf.1 _) _).unique ?_
  have dot : HasDerivAt (fun t : ℂ => (w + t • w') ⬝ᵥ (z + t • z')) (w' ⬝ᵥ z + w ⬝ᵥ z') 0 := by
    simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum (u := .univ) fun i _ =>
      ((hasDerivAt_mul_const (x := 0) (w' i)).const_add (w i)).fun_mul ((hasDerivAt_mul_const (z' i)).const_add (z i))
  simp only [← mulVec_smul, ← mulVec_add, ← append_smul, ← append_add, h.apply_eq hf _ (w + _)]
  refine (((dot.const_mul (k : ℂ)).div_const 2).fun_neg.cexp.fun_mul
    (hasDerivAt_line (analyticAt_restrict per (hf.1 _)) z')).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

theorem fderiv_origin (hf : f ∈ thetaFunctions Ω B) (z w : Fin g → ℂ) :
    fderiv ℂ f 0 (per⁻¹ *ᵥ Fin.append z w) = ∑ a, constantCoeff (pderiv a (frameGerm per f)) * z a := by
  simp only [((hasTaylor_frameGerm per (hf.1 0)).hasTaylor_pderiv _).constantCoeff_eq,
    ← ProP.Comparison.Model.fderiv_eq_sum_partialDeriv_mul, fderiv_restrict per (hf.1 _)]
  conv_lhs => rw [← add_zero z, ← zero_add w, append_add, mulVec_add, map_add,
    fderiv_horizontal hf (h.periods_eq_zero w)]
  simp [append_zero_zero]

theorem fderiv_eq_zero_iff (hf : f ∈ thetaFunctions Ω B) :
    fderiv ℂ f 0 = 0 ↔ ∀ a, constantCoeff (pderiv a (frameGerm per f)) = 0 := by
  refine ⟨fun e a => by simp [constantCoeff_pderiv_frameGerm per (hf.1 0), e], fun e => ?_⟩
  ext x
  obtain ⟨z, w, rfl⟩ := h.exists_eq x
  simp [h.fderiv_origin hf, e]

end IsFrame
end MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
