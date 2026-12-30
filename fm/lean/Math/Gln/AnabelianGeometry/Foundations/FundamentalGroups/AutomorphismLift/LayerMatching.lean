import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.ResiduesPreserved

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}

set_option maxHeartbeats 800000 in
theorem exists_match_reducedTower_aut_on_layer (hLi : ResidueAutomorphismLiftsToGalois) (hI : LayerElementRootOfSplitProduct)
    (W : ValuationSubring (twT k₁ L A l (Set.range S))) (hW : TowerValuationLiesOver O W) (hSt : IsGaloisStableTowerValuation W) :
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
      (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)))
      (hin : ∀ a : W, grdOneRed W a ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb))
      (τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb))
      (N : IntermediateField L (twT k₁ L A l (Set.range S))), grdOneLayer N →
      ∃ σ : towerGaloisGroup₂ k₁ L A l (Set.range S), ∀ (a : W), (a : twT k₁ L A l (Set.range S)) ∈ N →
        ∀ h : σ a ∈ W,
          ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
            (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) :
              AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ a, h⟩ := by
  intro Sb hin τ N hN
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  obtain ⟨hfin, hgal⟩ := hN
  have := hfin
  have := hgal
  have : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  have hjmem : ∀ r, LayerResidueFieldEmbedding W N r ∈ twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb) := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    exact hin _
  have hkeep := reducedTower_aut_preserves_layer_residues hI W hW hSt N ⟨hfin, hgal⟩ Sb
  choose f hf using fun r => hkeep τ r (hjmem r)
  choose g hg using fun r => hkeep τ.symm r (hjmem r)
  have jinj : Function.Injective (LayerResidueFieldEmbedding W N) := (LayerResidueFieldEmbedding W N).injective
  have hf' : ∀ r, (⟨_, hjmem (f r)⟩ : twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb)) = τ ⟨_, hjmem r⟩ := fun r => Subtype.ext (hf r)
  have hg' : ∀ r, (⟨_, hjmem (g r)⟩ : twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb)) = τ.symm ⟨_, hjmem r⟩ := fun r => Subtype.ext (hg r)
  have hmul : ∀ r s, (⟨_, hjmem (r * s)⟩ : twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb)) = ⟨_, hjmem r⟩ * ⟨_, hjmem s⟩ := fun r s => Subtype.ext (map_mul _ r s)
  have hadd : ∀ r s, (⟨_, hjmem (r + s)⟩ : twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb)) = ⟨_, hjmem r⟩ + ⟨_, hjmem s⟩ := fun r s => Subtype.ext (map_add _ r s)
  obtain ⟨φ, hφf⟩ : ∃ φ : IsLocalRing.ResidueField (W.comap (algebraMap N (twT k₁ L A l (Set.range S)))) ≃+*
      IsLocalRing.ResidueField (W.comap (algebraMap N (twT k₁ L A l (Set.range S)))), ∀ r, φ r = f r :=
    ⟨{ toFun := f,
       invFun := g,
       left_inv := fun r => jinj (by rw [hg, hf', AlgEquiv.symm_apply_apply]),
       right_inv := fun r => jinj (by rw [hf, hg', AlgEquiv.apply_symm_apply]),
       map_mul' := fun r s => jinj (by
         rw [map_mul, hf, hf, hf, hmul, map_mul]; rfl),
       map_add' := fun r s => jinj (by
         rw [map_add, hf, hf, hf, hadd, map_add]; rfl) }, fun _ => rfl⟩
  have hVst : ∀ ρ : N ≃ₐ[L] N, ∀ y, ρ y ∈ W.comap (algebraMap N (twT k₁ L A l (Set.range S))) ↔
      y ∈ W.comap (algebraMap N (twT k₁ L A l (Set.range S))) := by
    intro ρ y
    have h1 := hSt (ρ.liftNormal (twT k₁ L A l (Set.range S))) (algebraMap N _ y)
    rw [AlgEquiv.liftNormal_commutes] at h1
    exact h1
  have hφL : ∀ (x : L) (h : algebraMap L N x ∈ W.comap (algebraMap N (twT k₁ L A l (Set.range S)))),
      φ (IsLocalRing.residue _ ⟨_, h⟩) = IsLocalRing.residue _ ⟨_, h⟩ := by
    intro x h
    apply jinj
    rw [hφf, hf]
    have e : (⟨_, hjmem (IsLocalRing.residue _ ⟨_, h⟩)⟩ : twT (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
        (Set.range Sb)) = algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) _
          (IsLocalRing.residue (towerRingComapBase W) ⟨x, h⟩) := Subtype.ext rfl
    exact (congrArg Subtype.val (congrArg τ e)).trans ((congrArg Subtype.val (τ.commutes _)).trans (Subtype.ext_iff.1 e).symm)
  obtain ⟨ρ, hρ⟩ := hLi L N (W.comap (algebraMap N (twT k₁ L A l (Set.range S)))) hVst φ hφL
  refine ⟨ρ.liftNormal (twT k₁ L A l (Set.range S)), ?_⟩
  intro a ha h
  have hV0 : (⟨a, ha⟩ : N) ∈ W.comap (algebraMap N (twT k₁ L A l (Set.range S))) := by
    rw [ValuationSubring.mem_comap, IntermediateField.algebraMap_apply]; exact a.2
  have hc : (ρ.liftNormal (twT k₁ L A l (Set.range S))) (a : twT k₁ L A l (Set.range S)) =
      ((ρ ⟨a, ha⟩ : N) : twT k₁ L A l (Set.range S)) := by
    have h1 := AlgEquiv.liftNormal_commutes ρ (twT k₁ L A l (Set.range S)) (⟨a, ha⟩ : N)
    rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply] at h1
    exact h1
  have hρV : ρ ⟨a, ha⟩ ∈ W.comap (algebraMap N (twT k₁ L A l (Set.range S))) := (hVst ρ _).2 hV0
  have key := hρ ⟨⟨a, ha⟩, hV0⟩ hρV
  have e1 : grdOneRed W ⟨_, h⟩ =
      LayerResidueFieldEmbedding W N (IsLocalRing.residue _ ⟨ρ ⟨a, ha⟩, hρV⟩) := by
    rw [layerResidueFieldEmbedding_res]
    exact congrArg (grdOneRed W) (Subtype.ext hc)
  have e3 := hf (IsLocalRing.residue _ ⟨⟨a, ha⟩, hV0⟩)
  have e5 : (⟨grdOneRed W a, hin a⟩ : twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb)) = ⟨_, hjmem (IsLocalRing.residue _ ⟨⟨a, ha⟩, hV0⟩)⟩ :=
    Subtype.ext (layerResidueFieldEmbedding_res W N ⟨⟨a, ha⟩, hV0⟩).symm
  rw [e1, key, hφf, e5]
  exact e3.symm

end G
end PadicSections
