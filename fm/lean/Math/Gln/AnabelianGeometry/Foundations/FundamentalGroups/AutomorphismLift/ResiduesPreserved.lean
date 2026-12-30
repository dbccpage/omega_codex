import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.LayerComposition

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}

theorem reducedTower_aut_preserves_layer_residues (hI : LayerElementRootOfSplitProduct)
    (W : ValuationSubring (twT k₁ L A l (Set.range S))) (hW : TowerValuationLiesOver O W) (hSt : IsGaloisStableTowerValuation W)
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) (hN : grdOneLayer N) :
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
      (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)))
      (τ' : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb))
      (r : IsLocalRing.ResidueField (W.comap (algebraMap N (twT k₁ L A l (Set.range S)))))
      (hz : LayerResidueFieldEmbedding W N r ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)),
      ∃ r', LayerResidueFieldEmbedding W N r' = ((τ' ⟨_, hz⟩ : twT (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
        (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) := by
  intro Sb τ' r hz
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨s, P, has, hsN, hP⟩ := hI k₁ L A l n S W hSt N hN ⟨((a : N) : twT k₁ L A l (Set.range S)), a.2⟩ (a : N).2
  set Q := P.map (IsLocalRing.residue (towerRingComapBase W)) with hQdef
  have hQ : Q.map (baseResidueToAlgebraicClosure W) = (s.map fun b => X - C (ReductionToResidueAlgClosure W b)).prod := by
    rw [hQdef, Polynomial.map_map, towerBase_reduction_eq_reductionToResidueAlgClosure_comp, ← Polynomial.map_map, hP,
      Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    simp
  have hroot : ∀ y : AlgebraicClosure (IsLocalRing.ResidueField W),
      eval y (Q.map (baseResidueToAlgebraicClosure W)) = 0 → ∃ b ∈ s, ReductionToResidueAlgClosure W b = y := by
    intro y hy
    rw [hQ, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hy
    obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.1 hy
    refine ⟨b, hb, ?_⟩
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hb0
    exact (sub_eq_zero.1 hb0).symm
  have hAb : ∀ y : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
      ((aeval y Q : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) :
          AlgebraicClosure (IsLocalRing.ResidueField W)) = eval (y : AlgebraicClosure (IsLocalRing.ResidueField W)) (Q.map (baseResidueToAlgebraicClosure W)) := by
    intro y
    rw [← IntermediateField.aeval_coe, Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  have hx0 : aeval (⟨_, hz⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) Q = 0 := by
    apply Subtype.ext
    rw [hAb]
    change eval (ReductionToResidueAlgClosure W ⟨((a : N) : twT k₁ L A l (Set.range S)), a.2⟩) (Q.map (baseResidueToAlgebraicClosure W)) = 0
    rw [hQ, Polynomial.eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map]
    exact Multiset.mem_map.2 ⟨_, has, by simp⟩
  have hτ : aeval (τ' ⟨_, hz⟩) Q = 0 := by
    have h1 := Polynomial.aeval_algHom_apply τ'.toAlgHom (⟨_, hz⟩ : twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) Q
    rw [hx0, map_zero] at h1
    exact h1
  obtain ⟨b, hbs, hb⟩ := hroot _ (by rw [← hAb, hτ]; rfl)
  refine ⟨IsLocalRing.residue _ ⟨⟨b, hsN b hbs⟩, b.2⟩, ?_⟩
  rw [layerResidueFieldEmbedding_res, ← hb]
  rfl

end G
end PadicSections
