import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.FixedFieldInClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
set_option linter.style.haveILetI false

variable {M KK G : Type} [Field M] [Field KK] [Algebra M KK] [Group G] {af : G →* RingAut KK}
  {ι : KK →ₐ[M] AlgebraicClosure M} {ρ : GaM M →* G}

theorem exists_valuationSubring_decomposition_image_iff [CharZero M] (h : isEquivariantClosureEmbedding af ι ρ) (Oc : ValuationSubring KK) (Hc : Subgroup G)
    (hst : ∀ f : G, (∀ z : KK, z ∈ Oc ↔ af f z ∈ Oc) ↔ f ∈ Hc) :
    ∃ O' : ValuationSubring (AlgebraicClosure M), O'.comap (ι : KK →+* AlgebraicClosure M) = Oc ∧
      ∀ f : G, (∃ γ : GaM M, (∀ w, w ∈ O' ↔ γ w ∈ O') ∧ ρ γ = f) ↔ f ∈ Hc := by
  letI : Algebra KK (AlgebraicClosure M) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower M KK (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun m => (ι.commutes m).symm
  haveI : CharZero KK := charZero_of_injective_algebraMap (algebraMap M KK).injective
  haveI : Algebra.IsAlgebraic KK (AlgebraicClosure M) := Algebra.IsAlgebraic.tower_top (K := M) _
  haveI : IsAlgClosure KK (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  haveI : IsSepClosure KK (AlgebraicClosure M) := IsSepClosure.of_isAlgClosure_of_perfectField KK _
  haveI : IsGalois KK (AlgebraicClosure M) := inferInstance
  obtain ⟨O', hO'⟩ := exists_valuationSubring_comap_algebraMap_eq₄ (M := KK) (KK := AlgebraicClosure M) Oc
  have e : ∀ y : KK, ι y ∈ O' ↔ y ∈ Oc := fun y => by rw [← hO']; rfl
  refine ⟨O', hO', fun f => ⟨?_, fun hf => ?_⟩⟩
  · rintro ⟨γ, hγ, rfl⟩
    refine (hst _).1 fun z => ?_
    rw [← e, ← e, equivariantClosureEmbedding_apply_action h]
    exact hγ _
  · obtain ⟨γ0, h0⟩ := h.2.1 f
    have hf' := (hst f).2 hf
    obtain ⟨κ, hκ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := KK) O' (O'.comap γ0.toRingEquiv.toRingHom) fun z => by
      show ι z ∈ O' ↔ γ0 (ι z) ∈ O'
      rw [← h0, e, e]
      exact hf' z
    refine ⟨γ0 * κ.restrictScalars M, fun w => (hκ w).trans Iff.rfl, h.2.2.1 _ f fun z => ?_⟩
    rw [h0]
    show γ0 (ι z) = γ0 (κ (algebraMap KK (AlgebraicClosure M) z))
    rw [κ.commutes]
    rfl

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
