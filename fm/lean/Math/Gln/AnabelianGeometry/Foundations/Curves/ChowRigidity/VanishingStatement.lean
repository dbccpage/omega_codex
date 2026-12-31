import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.GenericPointStatement
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationPreservesValuationRing : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (L₁ : IntermediateField K Ω) (b : Ω), L₁ ≤ k0 K k Ω → b ∈ k0 K k Ω → b ^ p ∈ L₁ → b ∉ L₁ →
  ∀ D : Ω → Ω, DerOn (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}).toSubfield D →
    (∀ a ∈ C'.ptF L₁ P, D a = 0) → D b = 1 →
  ∀ (s : Sp Ω) (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
    ∀ a ∈ C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}, a ∈ s.w → D a ∈ s.w

def ConstantValueAtInfinityVanishes : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
    (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
      rp' P = C'.inf → Finsupp.mapDomain rp X ∈ B.Prin Ω C.F) →
  ∀ (L₁ : IntermediateField K Ω) (b : Ω), L₁ ≤ k0 K k Ω → b ∈ k0 K k Ω → b ^ p ∈ L₁ → b ∉ L₁ →
  ∀ (D : Ω → Ω) (δ : C.F → C.F) (y : C.Dv) (γ : C.CurvePlace₂ → C.F),
    DerOn (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}).toSubfield D →
    (∀ a ∈ C'.ptF L₁ P, D a = 0) → D b = 1 →
    IsDerivationLiftToFunctions C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) D δ →
    Δ.IsPolarPartOfDerivation (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) δ (Finsupp.single C.inf 0) →
    (∀ f ∈ C.FunctionSubfieldOver (C'.ptF L₁ P), δ f = 0) →
    y ∈ B.Prin Ω C.F → X + y ∈ RationallySpannedDivisors C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) →
    IsLocalEquationFamilyOver C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) (X + y) γ →
    ∀ h ∈ Δ.FormsWithBoundedPoles 0, h ∈ C.FunctionSubfieldOver ⊥ → Δ.av δ 0 (X + y) γ h ∈ k0 K k Ω → Δ.av δ 0 (X + y) γ h = 0

section

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem av_smul_add (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (δ : C.F → C.F) (x : C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) (a : Ω) (h h' : C.F) :
    Δ.av δ x X γ (a • h + h') = a * Δ.av δ x X γ h + Δ.av δ x X γ h' := by
  unfold CoordinateDerivation₂.av
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [mul_add, mul_smul_comm, residue_smul_add hp hU hC Δ V]

theorem av_zero_right (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (δ : C.F → C.F) (x : C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) : Δ.av δ x X γ 0 = 0 := by
  unfold CoordinateDerivation₂.av
  refine Finset.sum_eq_zero fun V _ => ?_
  rw [mul_zero, residue_zero₂ hp hU hC Δ]

theorem algebraMap_not_mem_functionsOver_of_not_mem (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (E : IntermediateField K Ω) {c : Ω} (hc : c ∉ E) : algebraMap Ω C.F c ∉ C.FunctionSubfieldOver E := by
  intro hc'
  set W : Submodule E Ω := Submodule.span E {1}
  have hcW : W.mkQ c ≠ 0 := by
    intro h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    apply hc
    rw [← hr, Algebra.smul_def, mul_one]
    exact r.2
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual E (Ω ⧸ W), φ (W.mkQ c) ≠ 0 := by
    by_contra h
    push Not at h
    exact hcW ((Module.forall_dual_apply_eq_zero_iff E _).1 h)
  set π : Ω →ₗ[E] E := (φ (W.mkQ c))⁻¹ • (φ.comp W.mkQ)
  have hπ1 : π 1 = 0 := by
    have h0 : W.mkQ (1 : Ω) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span rfl
    rw [LinearMap.smul_apply, LinearMap.comp_apply, h0, map_zero, smul_zero]
  have hπc : π c = 1 := by
    simp only [π, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hφ
  have h := placeDivisorFirstStatement_holds p K k Ω hp hU C hC E π 2 ![c, -1] ![1, algebraMap Ω C.F c]
    (fun i => by fin_cases i; exacts [one_mem _, hc'])
    (by simp [Fin.sum_univ_two, Algebra.smul_def])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hπc, map_neg, hπ1, neg_zero] at h
  simp at h

theorem infinite_of_isSepClosed (hK : IsSepClosed K) : Infinite K := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  haveI := h
  haveI : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  exact not_finite K

end

end PadicSections.G.Mv
