import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.ImageFixed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

section CoreC

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem grdOne2T1GenCoreC_surj (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (hSt : IsGaloisStableTowerValuation W) (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (U : Subgroup (N ≃ₐ[L] N)) [Fintype U]
    (hinv : ((Fintype.card U : twT k₁ L A l (Set.range S)))⁻¹ ∈ W)
    (hne : (Fintype.card U : twT k₁ L A l (Set.range S)) ≠ 0) :
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ (φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N)), (∀ (σ : N ≃ₐ[L] N) (a : W) (haN : (a : twT k₁ L A l (Set.range S)) ∈ N)
          (h : ((σ ⟨_, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W),
          ((φ σ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
            AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨_, h⟩) →
    ∀ z : layerResidueField W N, (∀ σ ∈ U, φ σ z = z) →
      ∃ r, grdOne2T1GenCorePsi W (grdOne2T1GenM N U) r = (z : AlgebraicClosure (IsLocalRing.ResidueField W)) := by
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  intro φ hφ z hz
  obtain ⟨a0, ha0N, ha0⟩ := grdOne2T1GenImg_mem W N z z.2
  haveI : Normal L (twT k₁ L A l (Set.range S)) := (isGalois_proLTower k₁ L A l (Set.range S)).to_normal
  let x0 : N := ⟨_, ha0N⟩
  have hσW : ∀ σ : N ≃ₐ[L] N, ((σ x0 : N) : twT k₁ L A l (Set.range S)) ∈ W := by
    intro σ
    have e := AlgEquiv.liftNormal_commutes σ (twT k₁ L A l (Set.range S)) x0
    have e2 : ((σ x0 : N) : twT k₁ L A l (Set.range S)) = σ.liftNormal (twT k₁ L A l (Set.range S)) (a0 : twT k₁ L A l (Set.range S)) :=
      e.symm
    rw [e2]
    exact (hSt (σ.liftNormal _) _).2 a0.2
  have hred : ∀ σ ∈ U, grdOneRed W ⟨_, hσW σ⟩ = (z : AlgebraicClosure (IsLocalRing.ResidueField W)) := by
    intro σ hσ
    have key := hφ σ a0 ha0N (hσW σ)
    have ez : (⟨grdOneRed W a0, IntermediateField.subset_adjoin _ _ ⟨a0, ha0N, rfl⟩⟩ : layerResidueField W N) = z :=
      Subtype.ext ha0
    rw [ez, hz σ hσ] at key
    exact key.symm
  let s : N := ∑ σ : U, (σ : N ≃ₐ[L] N) x0
  let b : N := (Fintype.card U : N)⁻¹ * s
  have hbfix : b ∈ IntermediateField.fixedField U := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    simp only [b, s, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : U)) _ _ (fun σ => by simp [AlgEquiv.mul_apply])
  have hbval : ((b : N) : twT k₁ L A l (Set.range S)) =
      ((Fintype.card U : twT k₁ L A l (Set.range S)))⁻¹ * ∑ σ : U, (((σ : N ≃ₐ[L] N) x0 : N) : twT k₁ L A l (Set.range S)) := by
    simp [b, s]
  have hbW : ((b : N) : twT k₁ L A l (Set.range S)) ∈ W := by
    rw [hbval]
    exact W.mul_mem _ _ hinv (W.toSubring.sum_mem fun σ _ => hσW σ)
  let b' : grdOne2T1GenM N U := ⟨_, (IntermediateField.mem_map _).2 ⟨b, hbfix, rfl⟩⟩
  have hb'W : b' ∈ W.comap (grdOne2T1GenM N U).val.toRingHom := hbW
  refine ⟨IsLocalRing.residue _ ⟨b', hb'W⟩, ?_⟩
  rw [grdOne2T1GenCorePsi_res]
  let f := (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
    (IsLocalRing.residue W)
  have hf : ∀ a, grdOneRed W a = f a := fun _ => rfl
  have hW1 : (⟨_, hbW⟩ : W) = ⟨_, hinv⟩ * ∑ σ : U, (⟨_, hσW σ⟩ : W) := by
    apply Subtype.ext
    rw [hbval]
    push_cast
    rfl
  have hc1 : (⟨_, hinv⟩ : W) * (Fintype.card U : W) = 1 := by
    apply Subtype.ext
    push_cast
    exact inv_mul_cancel₀ hne
  change grdOneRed W ⟨_, hbW⟩ = _
  rw [hf, hW1, map_mul, map_sum]
  rw [Finset.sum_congr rfl (fun (σ : U) _ => (hf _).symm.trans (hred (σ : N ≃ₐ[L] N) (Subtype.prop σ)))]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have : f ⟨_, hinv⟩ * (Fintype.card U : AlgebraicClosure (IsLocalRing.ResidueField W)) = 1 := by
    rw [← map_natCast f, ← map_mul, hc1, map_one]
  rw [this, one_mul]

end CoreC

end G
end PadicSections
