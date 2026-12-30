import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasisMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.GramMatrixMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AugmentationRelationMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Decomposition.FullRankPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationInvariance

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem gaussFieldComponentBound_holds {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : gaussFieldComponentBound S := fun hW _ =>
  AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A.componentDecompositionBound_of S (AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A.groupRingComponentBound_thm (S := S) AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationInvariance₂.small_translation_preserves_norm) hW

theorem invariant_almost_orthogonal_basis_of_base : ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G),
    admissibleBase S → 3 ≤ p → AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → ∀ (H : Subgroup G), IsOpen (H : Set G) →
    ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n →
    ∀ (Q : ℕ) (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (e : Fin m → Fin Q → S.Ainf),
      (∀ σ ∈ H, ∀ i j, Ut σ i j ∈ S.A n S.F') →
      (∀ σ ∈ H, ∀ v : Fin Q → S.Ainf, (∀ i, v i ∈ S.A n S.F') →
        vectorSpectralNorm S ((Ut σ).mulVec (entrywiseAction S σ v)) = vectorSpectralNorm S v) →
      (∀ k i, e k i ∈ S.A n S.F') →
      (∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') → ∑ k, la k • e k = 0 → la = 0) →
      (∀ σ ∈ H, ∀ k, (Ut σ).mulVec (entrywiseAction S σ (e k)) = e k) →
      ∃ U : Fin m → Fin m → S.PS, (∀ i k, U i k ∈ S.PolydiscTateAlgebra S.F') ∧ (∀ k, U k k ≠ 0) ∧
        ∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') →
          ∀ k, S.snorm (la k) * vectorSpectralNorm S (triangularCombination S U e k) ≤
            C * vectorSpectralNorm S (∑ j, la j • triangularCombination S U e j) :=
  fun p _ Cp _ _ _ _ _ G _ _ _ _ S hB hp3 hTB =>
    invariant_almost_orthogonal_basis p Cp G S hB hp3 hTB (gaussFieldComponentBound_holds S)

end AbsoluteGrothendieck.UniformSenBounds.Core
