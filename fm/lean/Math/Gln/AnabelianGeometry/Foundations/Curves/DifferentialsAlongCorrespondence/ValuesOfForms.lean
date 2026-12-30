import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.LiftedDerivationRegular
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def AdmissibleValuesAreFormValues : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
  ∀ (D : Ω → Ω) (δ : C.F → C.F) (γ : C.CurvePlace₂ → C.F), IsAdmissibleDifferentialChoice k Δ Δ' P X D δ γ →
    ∀ h ∈ Δ.FormsWithBoundedPoles 0, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω),
      C'.vl P f = Δ.av δ 0 X γ h → f ∈ Δ'.FormsWithBoundedPoles 0

def RationalFormMapExtends : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ (M : Submodule Ω C.F)
    (C' : Cv K Ω) (M' : Submodule Ω C'.F) (φ : C.F → C'.F),
    (∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → φ h ∈ M') →
    (∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → ∀ h' ∈ M, h' ∈ C.FunctionSubfieldOver (k0 K k Ω) → φ (h + h') = φ h + φ h') →
    (∀ c ∈ k0 K k Ω, ∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → φ (c • h) = c • φ h) →
    ∃ A : M →ₗ[Ω] M', ∀ h : M, (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) → ((A h : M') : C'.F) = φ h

namespace FormValueLinearity

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem inj {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    {P : C'.CurvePlace₂} (hP : C'.IsGenericPointOver (k0 K k Ω) P) {f g : C'.F} (hf : f ∈ C'.FunctionSubfieldOver (k0 K k Ω))
    (hg : g ∈ C'.FunctionSubfieldOver (k0 K k Ω)) (e : C'.vl P f = C'.vl P g) : f = g := by
  obtain ⟨f₀, _, hu⟩ := (((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).2.1 hP _
    (LiftedDerivationValues.val_mem hp hU hC' hP hg)).1
  exact (hu f ⟨hf, e⟩).trans (hu g ⟨hg, rfl⟩).symm

theorem functionsOver_mono₅ {C : Cv K Ω} {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' := by
  unfold Cv.FunctionSubfieldOver
  apply Subfield.closure_mono
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨a, h ha, rfl⟩

theorem alg_mem {C : Cv K Ω} {L : IntermediateField K Ω} {a : Ω} (ha : a ∈ L) :
    algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L :=
  Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)

theorem formValue_smul_add₂ {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (δ : C.F → C.F) (x : C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) (a : Ω) (h h' : C.F) :
    Δ.av δ x X γ (a • h + h') = a * Δ.av δ x X γ h + Δ.av δ x X γ h' := by
  unfold CoordinateDerivation₂.av
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← residue_smul_add hp hU hC Δ V]
  congr 1
  rw [mul_add, mul_smul_comm]

end FormValueLinearity

end PadicSections.G.Mv
