import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.LocalPower
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.GoodReduction
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.DeckAutomorphism
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.Unramified
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace K

open B V Polynomial

theorem existsKummerCover_holds : ExistsKummerCover := by
  intro k F _ _ _ _ hF l hl hlk f D hf hfD hnp
  have hirr : Irreducible (X ^ l - C f : F[X]) := X_pow_sub_C_irreducible_of_prime hl hnp
  have : Fact (Irreducible (X ^ l - C f : F[X])) := ⟨hirr⟩
  have hpos : 0 < l := hl.pos
  have : NeZero (l : k) := ⟨hlk⟩
  have hp0 : (X ^ l - C f : F[X]) ≠ 0 := hirr.ne_zero
  have hlF : (l : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact fun h => hlk ((algebraMap k F).injective (by rw [h, map_zero]))
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  have hζF : IsPrimitiveRoot (algebraMap k F ζ) l := hζ.map_of_injective (algebraMap k F).injective
  have hne : (primitiveRoots l F).Nonempty := ⟨_, (mem_primitiveRoots hpos).mpr hζF⟩
  let pb := AdjoinRoot.powerBasis hp0
  have hfin : FiniteDimensional F (AdjoinRoot (X ^ l - C f : F[X])) := pb.finite
  have hrk : Module.finrank F (AdjoinRoot (X ^ l - C f : F[X])) = l := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hy : (AdjoinRoot.root (X ^ l - C f : F[X])) ^ l =
      algebraMap F (AdjoinRoot (X ^ l - C f : F[X])) f := by
    have h := AdjoinRoot.eval₂_root (X ^ l - C f : F[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    exact h
  have hadj : IntermediateField.adjoin F {AdjoinRoot.root (X ^ l - C f : F[X])} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)).mpr (AdjoinRoot.adjoinRoot_eq_top)
  have := isSplittingField_AdjoinRoot_X_pow_sub_C hne hirr
  have hgal : IsGalois F (AdjoinRoot (X ^ l - C f : F[X])) :=
    IsGalois.of_separable_splitting_field (p := (X ^ l - C f : F[X])) (separable_X_pow_sub_C f hlF hf)
  have hF' : IsFunField k (AdjoinRoot (X ^ l - C f : F[X])) := PadicSections.H.isFunField_of_finiteDimensional₆ k F _ hF
  obtain ⟨σ, hσ, -⟩ := PadicSections.H.kummerDeckAutomorphism_holds F l f (algebraMap k F ζ) hpos hirr hζF
  have hdiv : PadicSections.H.OrderDivisibleEverywhere (K := k) l f :=
    exists_valuation_div_pow_eq_one₂ l f D hfD (PadicSections.V.CBaseT_base k F hF).2.1
  have hram := PadicSections.H.kummerCoverUnramifiedAlgClosed_of PadicSections.V.CBaseT_base k F (AdjoinRoot (X ^ l - C f : F[X])) hF hF'
    l f _ hpos hlk hy hadj hrk hdiv
  choose res hres using hram
  refine ⟨AdjoinRoot (X ^ l - C f : F[X]), inferInstance, inferInstance, inferInstance,
    inferInstance, hF',
    ⟨⟨AdjoinRoot.root _, ζ, σ, hy, hadj, hrk, hfin, hgal, hζ, ?_, res, hres⟩⟩⟩
  rw [hσ, ← IsScalarTower.algebraMap_apply]

end K
end PadicSections
