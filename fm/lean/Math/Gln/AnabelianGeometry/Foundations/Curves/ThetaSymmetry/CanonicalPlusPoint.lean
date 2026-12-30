import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.RiemannRochProducts
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.PrincipalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.PrincipalInvariance
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.BasePointFree
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Level

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {C : Cv K Ω}

theorem deg_two_smul_thetaCharacteristic (hC : C.IsCurveModelWithThetaCharacteristic) : (2 • C.κ).deg = 2 * (C.g : ℤ) - 2 := by
  rw [two_nsmul, curveDivisor_deg_add, hC.1.2.2.2.2.2.2.2.2.2.1]; ring

theorem deg_add_pnt (hC : C.IsCurveModelWithThetaCharacteristic) (D : C.Dv) (V : C.CurvePlace₂) : (D + C.pnt V).deg = D.deg + 1 := by
  rw [curveDivisor_deg_add, pnt, divisor_deg_single_of_isFunField hC.1.1]

theorem ell_two_smul_thetaCharacteristic_sub (hC : C.IsCurveModelWithThetaCharacteristic) (D : C.Dv) (hD : D.deg = (C.g : ℤ) - 1) :
    C.ℓ (2 • C.κ - D) = C.ℓ D := by
  obtain ⟨Kc, hKd, hRR⟩ := PadicSections.G.RiemannRochInterpolation.canon hC.1.1 hC.1.2.1
  have h2 := hRR (2 • C.κ)
  have hW : (Module.finrank Ω (B.LSp (2 • C.κ)) : ℤ) = C.g := by
    have := hC.2; unfold ℓ at this; rw [this]
  rw [hW, deg_two_smul_thetaCharacteristic hC] at h2
  have h1 : Module.finrank Ω (B.LSp (Kc - 2 • C.κ)) = 1 := by omega
  have hne : B.LSp (Kc - 2 • C.κ) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h1; exact zero_ne_one h1
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hdeg : (Kc - 2 • C.κ).deg = 0 := by
    rw [curveDivisor_deg_sub, deg_two_smul_thetaCharacteristic hC, hKd]; ring
  have hP : Kc - 2 • C.κ ∈ B.Prin Ω C.F :=
    PadicSections.G.PrincipalDivisorOfSection.mem_principal_of_inL_of_deg_eq_zero hC.1.1 hdeg hf0 ((RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅).1 hf)
  have hE : 2 • C.κ - D = (Kc - D) + -(Kc - 2 • C.κ) := by abel
  rw [hE, FieldOfClassZero.ell_add C (neg_mem hP)]
  have h3 := hRR D
  rw [hD] at h3
  unfold ℓ
  omega

theorem riemannRochSpace_canonical_add_point (hC : C.IsCurveModelWithThetaCharacteristic) (V : C.CurvePlace₂) : B.LSp (2 • C.κ + C.pnt V) = B.LSp (2 • C.κ) := by
  have hfin : ∀ A : C.Dv, FiniteDimensional Ω (B.LSp A) := fun A => (hC.1.2.1.1 A).1
  have hle : B.LSp (2 • C.κ) ≤ B.LSp (2 • C.κ + C.pnt V) :=
    riemannRochSpace_mono_of_isFunField hC.1.1 (by intro W; simp only [pnt, Finsupp.add_apply, le_add_iff_nonneg_right, Finsupp.single_apply]; split_ifs <;> omega)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := finrank_riemannRochSpace_of_deg_gt hC.1.1 hC.1.2.1 (D := 2 • C.κ + C.pnt V)
    (by rw [deg_add_pnt hC, deg_two_smul_thetaCharacteristic hC]; omega)
  rw [deg_add_pnt hC, deg_two_smul_thetaCharacteristic hC] at h1
  have := hC.2; unfold ℓ at this
  omega

end Cv

end PadicSections.G.ThetaVarieties
