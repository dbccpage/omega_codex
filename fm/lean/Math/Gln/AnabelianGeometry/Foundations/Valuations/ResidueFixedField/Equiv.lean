import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.Averages
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.Constants

noncomputable section

namespace PadicSections
namespace G

open B

section CoreD

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem grdOne2T1GenCoreD_equiv (O : ValuationSubring k₁) (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (hW : TowerValuationLiesOver O W) (hSt : IsGaloisStableTowerValuation W) (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (U : Subgroup (N ≃ₐ[L] N)) [Fintype U]
    (hinv : ((Fintype.card U : twT k₁ L A l (Set.range S)))⁻¹ ∈ W)
    (hne : (Fintype.card U : twT k₁ L A l (Set.range S)) ≠ 0) :
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ (φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N)), (∀ (σ : N ≃ₐ[L] N) (a : W) (haN : (a : twT k₁ L A l (Set.range S)) ∈ N)
          (h : ((σ ⟨_, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W),
          ((φ σ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
            AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨_, h⟩) →
      ∀ h : valuationLiesOverAlong (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)) O
          (W.comap (grdOne2T1GenM N U).val.toRingHom),
        letI := (grdOneResHom (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)) O
          (W.comap (grdOne2T1GenM N U).val.toRingHom) h).toAlgebra
        letI : Algebra (IsLocalRing.ResidueField O) (IntermediateField.fixedField (U.map φ.toMonoidHom)) :=
          ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (IntermediateField.fixedField (U.map φ.toMonoidHom))).comp
            (constantResidueToBaseResidue hW)).toAlgebra
        Nonempty (IsLocalRing.ResidueField (W.comap (grdOne2T1GenM N U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField O]
          IntermediateField.fixedField (U.map φ.toMonoidHom)) := by
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  intro φ hφ h
  letI := (grdOneResHom (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)) O
    (W.comap (grdOne2T1GenM N U).val.toRingHom) h).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField O) (IntermediateField.fixedField (U.map φ.toMonoidHom)) :=
    ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (IntermediateField.fixedField (U.map φ.toMonoidHom))).comp (constantResidueToBaseResidue hW)).toAlgebra
  let ψ := grdOne2T1GenCorePsi W (grdOne2T1GenM N U)
  have hmemE := residue_fixedField_image_mem W N U
  have hfix := grdOne2T1GenCoreB_fix W N U φ hφ
  have hE' : ∀ r, (⟨ψ r, hmemE r⟩ : layerResidueField W N) ∈ IntermediateField.fixedField (U.map φ.toMonoidHom) := by
    intro r
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hτ
    exact hfix r σ hσ
  let Ψ : IsLocalRing.ResidueField (W.comap (grdOne2T1GenM N U).val.toRingHom) →+* IntermediateField.fixedField (U.map φ.toMonoidHom) :=
    { toFun := fun r => ⟨⟨ψ r, hmemE r⟩, hE' r⟩
      map_one' := Subtype.ext (Subtype.ext (map_one ψ))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (map_mul ψ x y))
      map_zero' := Subtype.ext (Subtype.ext (map_zero ψ))
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add ψ x y)) }
  have hsurj : Function.Surjective Ψ := by
    intro z'
    have hz : ∀ σ ∈ U, φ σ z'.1 = z'.1 := by
      intro σ hσ
      have h1 := (IntermediateField.mem_fixedField_iff _ _).1 z'.2 (φ.toMonoidHom σ)
        (Subgroup.mem_map_of_mem _ hσ)
      rw [MulEquiv.coe_toMonoidHom] at h1
      exact h1
    have hs := grdOne2T1GenCoreC_surj W hSt N U hinv hne
    have hs2 := hs φ hφ
    have hr0 := hs2 z'.1
    have hr1 := hr0 hz
    obtain ⟨r, hr⟩ := hr1
    exact ⟨r, Subtype.ext (Subtype.ext hr)⟩
  let e0 := RingEquiv.ofBijective Ψ ⟨Ψ.injective, hsurj⟩
  refine ⟨AlgEquiv.ofRingEquiv (f := e0) (fun c => ?_)⟩
  exact Subtype.ext (Subtype.ext (grdOne2T1GenCoreD1_comm O W hW _ h c))

end CoreD

end G
end PadicSections
