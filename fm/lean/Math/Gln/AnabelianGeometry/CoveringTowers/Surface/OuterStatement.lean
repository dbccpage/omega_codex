import Gln.AnabelianGeometry.CoveringTowers.Statement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

section Outer

variable (Δ : Type) [Group Δ] [TopologicalSpace Δ]

def ContinuousAut : Type := Δ ≃ₜ* Δ

namespace ContinuousAut

instance instEquivLike : EquivLike (ContinuousAut Δ) Δ Δ := inferInstanceAs (EquivLike (Δ ≃ₜ* Δ) Δ Δ)

instance instMulEquivClass : MulEquivClass (ContinuousAut Δ) Δ Δ := inferInstanceAs (MulEquivClass (Δ ≃ₜ* Δ) Δ Δ)

instance instGroup : Group (ContinuousAut Δ) where
  mul α β := ContinuousMulEquiv.trans β α
  one := ContinuousMulEquiv.refl Δ
  inv := ContinuousMulEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := ContinuousMulEquiv.self_trans_symm

instance instTopologicalSpace : TopologicalSpace (ContinuousAut Δ) := .induced (fun α (x : Δ) => α x) inferInstance

def inner : Subgroup (ContinuousAut Δ) where
  carrier := {α | ∃ y, ∀ x, α x = y * x * y⁻¹}
  one_mem' := ⟨1, fun x => show x = _ by group⟩
  mul_mem' {α β} := fun ⟨y, hy⟩ ⟨z, hz⟩ => ⟨y * z, fun x => show α (β x) = _ by rw [hy, hz]; group⟩
  inv_mem' {α} := fun ⟨y, hy⟩ => ⟨y⁻¹, fun x =>
    (ContinuousMulEquiv.symm_apply_eq α).2 (show x = α _ by rw [hy]; group)⟩

instance instNormalInner : (inner Δ).Normal where
  conj_mem α := fun ⟨y, hy⟩ β => ⟨β y, fun x => show β (α (EquivLike.inv β x)) = _ by simp [hy]⟩

end ContinuousAut

abbrev OuterAut : Type := ContinuousAut Δ ⧸ ContinuousAut.inner Δ

variable {Δ} {G : ProfiniteGrp.{0}}

def Extension.Isomorphic (X X' : Extension Δ G) : Prop :=
  ∃ f : X.group ≃ₜ* X'.group, ∀ e, X'.proj (f e) = X.proj e

def Extension.Induces (X : Extension Δ G) (ω : G →ₜ* OuterAut Δ) : Prop :=
  ∃ i : Δ ≃ₜ* X.kernel, ∀ e : X.group,
    ∃ α : ContinuousAut Δ, ω (X.proj e) = α ∧ ∀ x, (i (α x) : X.group) = e * i x * e⁻¹

variable (Δ G) in
structure ExtensionsAreOuterActions : Prop where
  exists_action : ∀ X : Extension Δ G, ∃ ω, X.Induces ω
  exists_extension : ∀ ω : G →ₜ* OuterAut Δ, ∃ X : Extension Δ G, X.Induces ω
  isomorphic_iff : ∀ (X X' : Extension Δ G) (ω ω' : G →ₜ* OuterAut Δ), X.Induces ω → X'.Induces ω' →
    (X.Isomorphic X' ↔ ∃ a, ∀ γ, ω' γ = a * ω γ * a⁻¹)

end Outer

def OuterActionTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}), 2 ≤ g →
    ExtensionsAreOuterActions (SurfaceGroup p g) G ∧ ∀ k, 2 ≤ k →
      ExtensionsAreOuterActions (SurfaceGroup p g ⧸ derived (⊤ : Subgroup (SurfaceGroup p g)) k) G

def ExampleTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime], 2 ≤ g → ∃ (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G),
    (∃ Φ : Extension (SurfaceGroup p g) G, Φ.LiesOver ρ) ∧
      ∀ k, 1 ≤ k → ∃ X : Level p g k G, X.LiesOver ρ ∧ Nonempty (Lift X)

end MainClauses.AnabelianReciprocity.Tower
