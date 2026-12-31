import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.CanonicalPlusPoint
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.SpecialDivisor

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {C : Cv K Ω}

def ResidueCoefficient (Φ : C.Frm) (V : C.CurvePlace₂) (f : C.F) : Ω := C.cf V (Φ.t V) ((2 • C.κ) V + 1) f

omit [IsAlgClosed Ω] in
theorem residueCoefficient_smul_add_smul (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (V : C.CurvePlace₂) (a b : Ω) (f f' : C.F) :
    ResidueCoefficient Φ V (a • f + b • f') = a * ResidueCoefficient Φ V f + b * ResidueCoefficient Φ V f' := by
  unfold ResidueCoefficient
  have h1 := (hc V (Φ.t V) (Φ.ht V)).2.1 ((2 • C.κ) V + 1) a f (b • f')
  have h2 := (hc V (Φ.t V) (Φ.ht V)).2.1 ((2 • C.κ) V + 1) b f' 0
  rw [add_zero, laurentCoeff_zero hc (Φ.ht V), add_zero] at h2
  rw [h1, h2]

omit [IsAlgClosed Ω] in
theorem mem_sub_point_iff_residueCoefficient_eq_zero (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {Z : C.Dv} {V : C.CurvePlace₂}
    (hZ : Z V = (2 • C.κ) V + 1) {f : C.F} (hf : f ∈ B.LSp Z) :
    f ∈ B.LSp (Z - C.pnt V) ↔ ResidueCoefficient Φ V f = 0 := by
  unfold ResidueCoefficient; rw [← hZ]; exact mem_sub_point_iff_frame_laurentCoeff_eq_zero hc Φ hf V

omit [IsAlgClosed Ω] in
theorem divisor_add_point_apply (D : C.Dv) (A V : C.CurvePlace₂) : (D + C.pnt A) V = D V + if A = V then 1 else 0 := by
  simp only [pnt, Finsupp.add_apply, Finsupp.single_apply]

theorem residueCoefficient_eq_zero_of_eq_zero (hC : C.IsCurveModelWithThetaCharacteristic) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {V V' : C.CurvePlace₂} (hne : V ≠ V') {f : C.F}
    (hf : f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt V')) (h0 : ResidueCoefficient Φ V f = 0) :
    ResidueCoefficient Φ V' f = 0 := by
  have hV : (2 • C.κ + C.pnt V + C.pnt V') V = (2 • C.κ) V + 1 := by
    rw [divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hne.symm]; ring
  have hV' : (2 • C.κ + C.pnt V + C.pnt V') V' = (2 • C.κ) V' + 1 := by
    rw [divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hne]; ring
  have h1 := (mem_sub_point_iff_residueCoefficient_eq_zero hc Φ hV hf).2 h0
  rw [show 2 • C.κ + C.pnt V + C.pnt V' - C.pnt V = 2 • C.κ + C.pnt V' by abel,
    riemannRochSpace_canonical_add_point hC] at h1
  refine (mem_sub_point_iff_residueCoefficient_eq_zero hc Φ hV' hf).1 ?_
  rw [show 2 • C.κ + C.pnt V + C.pnt V' - C.pnt V' = 2 • C.κ + C.pnt V by abel, riemannRochSpace_canonical_add_point hC]
  exact h1

theorem residueCoefficient_cross_mul (hC : C.IsCurveModelWithThetaCharacteristic) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {V V' : C.CurvePlace₂} (hne : V ≠ V')
    {f f₁ : C.F} (hf : f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt V'))
    (hf₁ : f₁ ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt V')) :
    ResidueCoefficient Φ V f * ResidueCoefficient Φ V' f₁ = ResidueCoefficient Φ V f₁ * ResidueCoefficient Φ V' f := by
  have hg : ResidueCoefficient Φ V f₁ • f + (-ResidueCoefficient Φ V f) • f₁ ∈
      B.LSp (2 • C.κ + C.pnt V + C.pnt V') :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hf₁)
  have h0 : ResidueCoefficient Φ V (ResidueCoefficient Φ V f₁ • f + (-ResidueCoefficient Φ V f) • f₁) = 0 := by
    rw [residueCoefficient_smul_add_smul hc]; ring
  have h1 := residueCoefficient_eq_zero_of_eq_zero hC hc Φ hne hg h0
  rw [residueCoefficient_smul_add_smul hc] at h1
  linear_combination -h1

theorem exists_residueCoefficient_ne_zero_pair (hC : C.IsCurveModelWithThetaCharacteristic) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {V P : C.CurvePlace₂} (hne : V ≠ P) :
    ∃ f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt P),
      ResidueCoefficient Φ V f ≠ 0 ∧ ResidueCoefficient Φ P f ≠ 0 := by
  obtain ⟨f, hf, hf'⟩ := exists_mem_riemannRochSpace_notMem_sub_single hC.1.1 hC.1.2.1 (D := 2 • C.κ + C.pnt V + C.pnt P) V
    (by rw [deg_add_pnt hC, deg_add_pnt hC, deg_two_smul_thetaCharacteristic hC]; omega)
  have hV : (2 • C.κ + C.pnt V + C.pnt P) V = (2 • C.κ) V + 1 := by
    rw [divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hne.symm]; ring
  have h1 : ResidueCoefficient Φ V f ≠ 0 := fun h => hf' ((mem_sub_point_iff_residueCoefficient_eq_zero hc Φ hV hf).2 h)
  refine ⟨f, hf, h1, fun h => h1 ?_⟩
  have hf2 : f ∈ B.LSp (2 • C.κ + C.pnt P + C.pnt V) := by rwa [add_right_comm]
  exact residueCoefficient_eq_zero_of_eq_zero hC hc Φ hne.symm hf2 h

end Cv

end PadicSections.G.ThetaVarieties
