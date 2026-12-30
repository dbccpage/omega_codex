import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.BaseChangeConstants

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem mem_k0 (x : Ω) : x ∈ k0 K k Ω ↔ ∃ y : k, algebraMap k Ω y = x := by
  simp [k0, AlgHom.mem_fieldRange]

theorem restrictScalars_base_field : (k0 k k Ω).restrictScalars K = k0 K k Ω := by
  ext x; rw [IntermediateField.mem_restrictScalars, mem_k0, mem_k0]

theorem restrictScalarsAutHom_fixes_base (σ : Ω ≃ₐ[k] Ω) : ∀ c ∈ k0 K k Ω, (restrictScalarsAutHom K k Ω σ) c = c := by
  intro c hc
  obtain ⟨y, rfl⟩ := (mem_k0 c).1 hc
  exact σ.commutes y

def lft (σ : Ω ≃ₐ[K] Ω) (h : ∀ c ∈ k0 K k Ω, σ c = c) : Ω ≃ₐ[k] Ω :=
  { σ.toRingEquiv with commutes' := fun c => h _ ((mem_k0 _).2 ⟨c, rfl⟩) }

theorem restrictScalarsAutHom_lift (σ : Ω ≃ₐ[K] Ω) (h : ∀ c ∈ k0 K k Ω, σ c = c) : restrictScalarsAutHom K k Ω (lft σ h) = σ := by
  ext x; rfl

theorem liftAut_apply (σ : Ω ≃ₐ[K] Ω) (h : ∀ c ∈ k0 K k Ω, σ c = c) (x : Ω) : lft σ h x = σ x := rfl

theorem restrictScalarsAutHom_apply (σ : Ω ≃ₐ[k] Ω) (x : Ω) : restrictScalarsAutHom K k Ω σ x = σ x := rfl

theorem baseChange_smul_eq_restrictScalarsAutHom_smul (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[k] Ω) (X : T.M) :
    @HSMul.hSMul _ (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).M (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).M _ σ X = restrictScalarsAutHom K k Ω σ • X := rfl

def ofK (L : IntermediateField K Ω) (h : k0 K k Ω ≤ L) : IntermediateField k Ω :=
  { L.toSubfield with algebraMap_mem' := fun c => h ((mem_k0 _).2 ⟨c, rfl⟩) }

theorem intermediateField_of_base_restrictScalars (L : IntermediateField K Ω) (h : k0 K k Ω ≤ L) : (ofK (k := k) L h).restrictScalars K = L := by
  ext x; rfl

theorem mem_ofK (L : IntermediateField K Ω) (h : k0 K k Ω ≤ L) (x : Ω) : x ∈ ofK (k := k) L h ↔ x ∈ L :=
  Iff.rfl

theorem base_field_le_restrictScalars (L : IntermediateField k Ω) : k0 K k Ω ≤ L.restrictScalars K := by
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_k0 x).1 hx
  exact L.algebraMap_mem y

theorem fixed_algebraicBaseChange_iff (T : ThetaVarietyData K Ω) (L : IntermediateField k Ω) (X : T.M) :
    (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).IsFixedOverSubfield L X ↔ T.IsFixedOverSubfield (L.restrictScalars K) X := by
  constructor
  · intro h σ hσ
    have h0 : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (base_field_le_restrictScalars L hc)
    have := h (lft σ h0) (fun c hc => hσ c hc)
    rw [baseChange_smul_eq_restrictScalarsAutHom_smul, restrictScalarsAutHom_lift] at this
    exact this
  · intro h σ hσ
    rw [baseChange_smul_eq_restrictScalarsAutHom_smul]
    exact h _ (fun c hc => hσ c hc)

end PadicSections.G.BaseChangeConstants
