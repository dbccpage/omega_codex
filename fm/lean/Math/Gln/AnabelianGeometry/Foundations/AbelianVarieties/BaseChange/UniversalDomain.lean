import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange

noncomputable section

open Classical

namespace PadicSections.G.UniversalDomainBaseChange

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {K' : IntermediateField K Ω}

theorem fs (A B : Type) [Field A] [Field B] [Algebra A B] : FaithfulSMul A B :=
  (faithfulSMul_iff_algebraMap_injective A B).mpr (algebraMap A B).injective

def lf (σ : Ω ≃ₐ[K] Ω) (h : ∀ c ∈ K', σ c = c) : Ω ≃ₐ[K'] Ω :=
  { σ.toRingEquiv with commutes' := fun r => h r r.2 }

theorem restrictScalarsAut_lift (σ : Ω ≃ₐ[K] Ω) (h : ∀ c ∈ K', σ c = c) : rsK K' (lf σ h) = σ := by
  ext x; rfl

theorem restrictScalarsAut_apply₂ (τ : Ω ≃ₐ[K'] Ω) (x : Ω) : rsK K' τ x = τ x := rfl

theorem le_res (L : IntermediateField K' Ω) : K' ≤ L.restrictScalars K := by
  intro c hc
  exact L.algebraMap_mem ⟨c, hc⟩

theorem fixed_baseChange_iff (T : ThetaVarietyData K Ω) (L : IntermediateField K' Ω) (X : T.M) :
    (Bcd T K').IsFixedOverSubfield L X ↔ T.IsFixedOverSubfield (L.restrictScalars K) X := by
  constructor
  · intro hX σ hσ
    have h' : ∀ c ∈ K', σ c = c := fun c hc => hσ c (le_res L hc)
    have := hX (lf σ h') (fun c hc => hσ c hc)
    rw [← restrictScalarsAut_lift σ h']
    exact this
  · intro hX τ hτ
    exact hX (rsK K' τ) (fun c hc => hτ c hc)

theorem res_sup (L : IntermediateField K' Ω) (F : IntermediateField K Ω) :
    (L ⊔ IntermediateField.adjoin K' (F : Set Ω)).restrictScalars K = L.restrictScalars K ⊔ F := by
  rw [← IntermediateField.restrictScalars_sup, IntermediateField.restrictScalars_adjoin_eq_sup,
    IntermediateField.adjoin_self, ← sup_assoc, sup_eq_left.mpr (le_res L)]

theorem cl_iff (hK : Algebra.trdeg K K' < Cardinal.aleph0) (L : IntermediateField K' Ω) :
    IsAlgClosedFiniteTrdeg L ↔ IsAlgClosedFiniteTrdeg (L.restrictScalars K) := by
  have := fs K' L
  have e := trdeg_add_eq K K' (A := L)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show Algebra.trdeg K L < Cardinal.aleph0
    rw [← e]; exact Cardinal.add_lt_aleph0 hK h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h2' : Algebra.trdeg K L < Cardinal.aleph0 := h2
    rw [← e] at h2'
    exact lt_of_le_of_lt le_add_self h2'

theorem um_algebraicClosure_of_trdeg_lt_aleph0 (p : ℕ) {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hU : IsUniversalDomain p K k Ω) (hK : Algebra.trdeg K K' < Cardinal.aleph0) :
    IsUniversalDomain p K' (algebraicClosure K' Ω) Ω := by
  obtain ⟨hc, hk, hΩ, ht⟩ := hU
  have := hc
  have := hΩ
  have : Algebra.IsAlgebraic K k := hk.isAlgebraic
  refine ⟨charP_of_injective_algebraMap (algebraMap K K').injective p, inferInstance, hΩ, ?_⟩
  have e1 := trdeg_add_eq K k (A := Ω)
  have e2 := trdeg_add_eq K K' (A := Ω)
  have := fs K' (algebraicClosure K' Ω)
  have e3 := trdeg_add_eq K' (algebraicClosure K' Ω) (A := Ω)
  rw [trdeg_eq_zero, zero_add] at e1 e3
  rw [e3]
  by_contra hlt
  rw [not_le] at hlt
  have : Algebra.trdeg K Ω < Cardinal.aleph0 := by rw [← e2]; exact Cardinal.add_lt_aleph0 hK hlt
  rw [← e1] at this
  exact absurd ht (not_le.mpr this)

end PadicSections.G.UniversalDomainBaseChange
