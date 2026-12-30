import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ExampleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.TowerOfQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.CurveToSolutionSubfield

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem finiteDimensional_adjoin_range_algHom {F K B C : Type} [Field F] [Field K] [Field B] [Field C] [Algebra F K] [FiniteDimensional F K] [Algebra F B]
    [Algebra F C] [Algebra B C] [IsScalarTower F B C] (f : K →ₐ[F] C) : FiniteDimensional B (adjoin B (Set.range f)) := by
  let v := Module.finBasis F K
  have h : adjoin B (Set.range f) = adjoin B (Set.range fun i => f (v i)) := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
    rintro _ ⟨x, rfl⟩
    rw [← v.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply F B C]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩)
  rw [h]
  refine finiteDimensional_adjoin ?_
  rintro _ ⟨i, rfl⟩
  exact ((Algebra.IsIntegral.isIntegral (R := F) (v i)).map f).tower_top

theorem memil_of (hn : CurveWithDoubleCoverExists) (b3 : SurfaceQuotientCurveDescent) (il : LocalSurfaceQuotientCriterion) : SurfaceQuotientPadicExample := by
  intro p g hq h2 hg A
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨K, Ω, _, iK, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr⟩ := hn ℚ g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : Algebra.IsAlgebraic ℚ (algebraicClosure K Ω) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : algebraicClosure K Ω →+* Qb p := (IsAlgClosed.lift : algebraicClosure K Ω →ₐ[ℚ] Qb p).toRingHom
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hQ, hC, -⟩ := im_core inF pk geometricGroup_comparison prp_holds p h2 hg ⟨ι⟩ hML hM hL hG hr
  have hl : Lc p ι := finiteDimensional_adjoin_range_algHom (B := ℚ_[p]) (ι.comp (algebraMap K _)).toRatAlgHom
  obtain ⟨T, e, hT⟩ := (geometricQuotientTower_of geometricGroup_comparison p K Ω L ∅ hL Q h hQ).1
  obtain ⟨K1, h1, -⟩ := curve_gives_solutionSubfield_of_genusOverAlgebraicClosure prp_holds (geometricQuotientTower_of geometricGroup_comparison) (genusOverAlgebraicClosure_of_groupComparison geometricGroup_comparison (geometricQuotientTower_of geometricGroup_comparison))
    p K Ω Q L ∅ g a b h h2 hL hS hQ ⟨ι⟩ T e hT M hC
  have hc := (b3 p K Ω Q L ∅ g a b h h2 hL hS hQ ⟨ι⟩ T e hT).2 ⟨K1, h1⟩
  exact A p K Ω Q L ∅ g a b h h2 hL hS hQ rfl rfl ι hl ⟨hc, (il p K Ω Q L ∅ g a b h h2 hL hS hQ ι hl).1 hc⟩
end ProPGrothendieck
