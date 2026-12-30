import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem residue_sub₂ (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (V : C.CurvePlace₂) (x y : C.F) : Δ.rs V (x - y) = Δ.rs V x - Δ.rs V y := by
  have h := residue_smul_add hp hU hC Δ V (-1) y x
  rw [neg_one_smul, neg_one_mul, neg_add_eq_sub, neg_add_eq_sub] at h
  exact h

theorem residue_add₂ (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (V : C.CurvePlace₂) (x y : C.F) : Δ.rs V (x + y) = Δ.rs V x + Δ.rs V y := by
  have h := residue_smul_add hp hU hC Δ V 1 x y
  rw [one_smul, one_mul] at h
  exact h

theorem residue_zero₂ (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (V : C.CurvePlace₂) : Δ.rs V 0 = 0 := by
  have h := residue_sub₂ hp hU hC Δ V 0 0
  rw [sub_self, sub_self] at h
  exact h

theorem adelePairing_sub_right (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (ξ : C.CurvePlace₂ →₀ C.F) (h h' : C.F) : Δ.pr ξ (h - h') = Δ.pr ξ h - Δ.pr ξ h' := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun V _ => ?_
  simp only [mul_sub, residue_sub₂ hp hU hC Δ]

theorem adelePairing_add_left (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (ξ ξ' : C.CurvePlace₂ →₀ C.F) (h : C.F) : Δ.pr (ξ + ξ') h = Δ.pr ξ h + Δ.pr ξ' h := by
  unfold CoordinateDerivation₂.pr
  rw [Finsupp.sum_add_index']
  · intro V; rw [zero_mul, residue_zero₂ hp hU hC Δ]
  · intro V a b; rw [add_mul, residue_add₂ hp hU hC Δ]

end L

def PairingIndependentOfChoice : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) (ζ ζ' : C'.CurvePlace₂ →₀ C'.F), IsPointFieldDegreeZeroDivisor k C P X → IsRationalRepartition k C ξ →
    PhR k p Δ Δ' P X ξ ζ → PhR k p Δ Δ' P X ξ ζ' →
    ∀ η : Δ'.FormsWithBoundedPoles 0, Δ'.pr ζ η = Δ'.pr ζ' η

def ExistsLinearPairingAdjoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X → ∃ B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0, ∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ →
    ∃ ζ : C'.CurvePlace₂ →₀ C'.F, PhR k p Δ Δ' P X ξ ζ ∧ ∀ η : Δ'.FormsWithBoundedPoles 0, Δ'.pr ζ η = Δ.pr ξ (B η)

def RationalPairingsSeparateForms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ h ∈ Δ.FormsWithBoundedPoles 0, (∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ → Δ.pr ξ h = 0) → h = 0

end PadicSections.G.Mv
