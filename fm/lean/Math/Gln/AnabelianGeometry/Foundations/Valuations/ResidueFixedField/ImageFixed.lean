import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.ResidueMap

noncomputable section

namespace PadicSections
namespace G

open B

section CoreB

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem grdOne2T1GenCoreB_pre (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (U : Subgroup (N ≃ₐ[L] N)) (x : grdOne2T1GenM N U) :
    ∃ y : N, y ∈ IntermediateField.fixedField U ∧ (y : twT k₁ L A l (Set.range S)) = x := by
  obtain ⟨y, hy, e⟩ := (IntermediateField.mem_map _).1 x.2
  exact ⟨y, hy, e⟩

theorem residue_fixedField_image_mem (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) (U : Subgroup (N ≃ₐ[L] N)) :
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ r, grdOne2T1GenCorePsi W (grdOne2T1GenM N U) r ∈ layerResidueField W N := by
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  intro r
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  rw [grdOne2T1GenCorePsi_res]
  obtain ⟨y, -, hy⟩ := grdOne2T1GenCoreB_pre N U (a : grdOne2T1GenM N U)
  have haN : ((a : grdOne2T1GenM N U) : twT k₁ L A l (Set.range S)) ∈ N := by rw [← hy]; exact y.2
  exact IntermediateField.subset_adjoin _ _ ⟨⟨_, a.2⟩, haN, rfl⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem grdOne2T1GenCoreB_fix (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) (U : Subgroup (N ≃ₐ[L] N)) :
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ (φ : (N ≃ₐ[L] N) ≃* (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N)), (∀ (σ : N ≃ₐ[L] N) (a : W) (haN : (a : twT k₁ L A l (Set.range S)) ∈ N)
          (h : ((σ ⟨_, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W),
          ((φ σ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
            AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨_, h⟩) →
    ∀ r, ∀ σ ∈ U, φ σ ⟨_, residue_fixedField_image_mem W N U r⟩ = ⟨_, residue_fixedField_image_mem W N U r⟩ := by
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  intro φ hφ r σ hσ
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨y, hyU, hy⟩ := grdOne2T1GenCoreB_pre N U (a : grdOne2T1GenM N U)
  have haN : ((a : grdOne2T1GenM N U) : twT k₁ L A l (Set.range S)) ∈ N := by rw [← hy]; exact y.2
  have hyeq : (⟨_, haN⟩ : N) = y := Subtype.ext hy.symm
  have hσy : σ y = y := (IntermediateField.mem_fixedField_iff _ _).1 hyU σ hσ
  have hmem : ((σ ⟨_, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W := by
    rw [hyeq, hσy, hy]; exact a.2
  have key := hφ σ ⟨_, a.2⟩ haN hmem
  apply Subtype.ext
  have e1 : (⟨grdOne2T1GenCorePsi W (grdOne2T1GenM N U) (IsLocalRing.residue _ a),
      residue_fixedField_image_mem W N U _⟩ : layerResidueField W N) =
      ⟨grdOneRed W ⟨_, a.2⟩, IntermediateField.subset_adjoin _ _ ⟨⟨_, a.2⟩, haN, rfl⟩⟩ :=
    Subtype.ext (grdOne2T1GenCorePsi_res W _ a)
  rw [e1]
  refine key.trans ?_
  show grdOneRed W ⟨_, hmem⟩ = grdOneRed W ⟨_, a.2⟩
  congr 2
  rw [hyeq, hσy, hy]
  rfl

end CoreB

end G
end PadicSections
