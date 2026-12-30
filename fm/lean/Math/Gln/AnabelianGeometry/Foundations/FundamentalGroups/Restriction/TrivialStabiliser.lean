import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.ValuationSubringTransitivity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

namespace PadicSections
namespace G
namespace FixedFieldNormalClosure

open B

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem normal_fixedField {E₁ : IntermediateField L A} [IsGalois L E₁]
    (J : Subgroup (E₁ ≃ₐ[L] E₁)) [J.Normal] : Normal L (IntermediateField.fixedField J) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  rintro σ _ ⟨z, hz, rfl⟩
  intro j
  have hj : σ⁻¹ * j.1 * σ ∈ J := by
    have := Subgroup.Normal.conj_mem (inferInstance : J.Normal) j.1 j.2 σ⁻¹
    simpa using this
  have h1 := hz ⟨_, hj⟩
  change (σ⁻¹ * j.1 * σ) z = z at h1
  change j.1 (σ z) = σ z
  have h2 : σ ((σ⁻¹ * j.1 * σ) z) = σ z := by rw [h1]
  simpa [AlgEquiv.mul_apply] using h2

theorem normalClosure_le_fixedField {E₁ : IntermediateField L A} [IsGalois L E₁]
    (J : Subgroup (E₁ ≃ₐ[L] E₁)) [J.Normal] (a : E₁) (ha : a ∈ IntermediateField.fixedField J) :
    IntermediateField.normalClosure L (IntermediateField.adjoin L {a}) E₁ ≤
      IntermediateField.fixedField J := by
  have := normal_fixedField J
  rw [IntermediateField.normalClosure_le_iff_of_normal]
  exact IntermediateField.adjoin_simple_le_iff.2 ha

theorem index_fixingSubgroup {E₁ : IntermediateField L A} [IsGalois L E₁]
    (E : IntermediateField L E₁) [FiniteDimensional L E] [IsGalois L E] :
    E.fixingSubgroup.index = Module.finrank L E := by
  rw [← IntermediateField.restrictNormalHom_ker E, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (AlgEquiv.restrictNormalHom_surjective E₁), Subgroup.card_top,
    IsGalois.card_aut_eq_finrank]

theorem stab_trivial {k : Type} [Field k] [Algebra k L] {E E₁ : IntermediateField L A}
    [IsGalois L E₁] (hE : E ≤ E₁) (J : Subgroup (E₁ ≃ₐ[L] E₁)) (x : ValuationSubring L)
    (hJ : ∀ W : ValuationSubring E₁, W ≠ ⊤ → (∀ c : k, algebraMap L E₁ (algebraMap k L c) ∈ W) →
      W.comap (algebraMap L E₁) = x → ∀ ρ : E₁ ≃ₐ[L] E₁, (∀ b, ρ b ∈ W ↔ b ∈ W) → ρ ∈ J)
    (hfix : ∀ j ∈ J, ∀ y : E,
      j (IntermediateField.inclusion hE y) = IntermediateField.inclusion hE y)
    (WE : ValuationSubring E) (hne : WE ≠ ⊤)
    (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ WE)
    (hx : WE.comap (algebraMap L E) = x) (g : E ≃ₐ[L] E) (hg : ∀ a, g a ∈ WE ↔ a ∈ WE) :
    g = 1 := by
  let _ : Algebra E E₁ := (IntermediateField.inclusion hE).toRingHom.toAlgebra
  have hmap : ∀ y : E, algebraMap E E₁ y = IntermediateField.inclusion hE y := fun _ => rfl
  have _ : IsScalarTower L E E₁ := IsScalarTower.of_algebraMap_eq fun c =>
    ((IntermediateField.inclusion hE).commutes c).symm
  let _ : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  let _ : Algebra k E₁ := ((algebraMap L E₁).comp (algebraMap k L)).toAlgebra
  have _ : IsScalarTower k E E₁ := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap L E₁ (algebraMap k L c) = algebraMap E E₁ (algebraMap L E (algebraMap k L c))
    exact IsScalarTower.algebraMap_apply L E E₁ _
  obtain ⟨P, hP⟩ := exists_place_comap_eq₅ (K := k) (F := E) (F' := E₁) ⟨WE, hk, hne⟩
  have hPx : P.1.comap (algebraMap L E₁) = x := by
    rw [IsScalarTower.algebraMap_eq L E E₁, ← ValuationSubring.comap_comap, hP]
    exact hx
  let τ : E₁ ≃ₐ[L] E₁ := g.liftNormal E₁
  have hτ : ∀ y : E, τ (algebraMap E E₁ y) = algebraMap E E₁ (g y) :=
    AlgEquiv.liftNormal_commutes g E₁
  let W' : ValuationSubring E₁ := P.1.comap (τ.symm : E₁ →+* E₁)
  have hW' : ∀ b, b ∈ W' ↔ τ.symm b ∈ P.1 := fun b => Iff.rfl
  have hτs : ∀ y : E, τ.symm (algebraMap E E₁ y) = algebraMap E E₁ (g.symm y) := fun y => by
    rw [AlgEquiv.symm_apply_eq, hτ, AlgEquiv.apply_symm_apply]
  have hPm : ∀ y : E, algebraMap E E₁ y ∈ P.1 ↔ y ∈ WE := fun y => by
    have hP' : P.1.comap (algebraMap E E₁) = WE := hP
    rw [← hP']
    exact Iff.rfl
  obtain ⟨gg, hgg1, hgg2⟩ := exists_fixing_algEquiv_conj_valuationSubring E E₁ hE inferInstance P.1 W' (fun y => by
    rw [← hmap, hW', hτs, hPm, hPm]
    have := hg (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this)
  let ρ : E₁ ≃ₐ[L] E₁ := gg.symm * τ
  have hρ : ∀ b, ρ b ∈ P.1 ↔ b ∈ P.1 := fun b => by
    rw [AlgEquiv.mul_apply, ← hgg2, hW', AlgEquiv.symm_apply_apply]
  have hρJ := hJ P.1 P.2.2 P.2.1 hPx ρ hρ
  refine AlgEquiv.ext fun y => ?_
  rw [AlgEquiv.one_apply]
  have h1 := hfix ρ hρJ y
  rw [← hmap, AlgEquiv.mul_apply, hτ] at h1
  apply (algebraMap E E₁).injective
  rw [← h1]
  exact ((AlgEquiv.symm_apply_eq gg).2 (hgg1 (g y)).symm).symm

end FixedFieldNormalClosure
end G
end PadicSections
