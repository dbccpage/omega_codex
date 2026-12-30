import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.LocalPower
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.GoodReduction
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.Unramified
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem key_isFunField_cyclicCover_of_adjoin_root (k F K : Type) [Field k] [IsAlgClosed k] [Field F] [Field K] [Algebra k F]
    [Algebra k K] [Algebra F K] [IsScalarTower k F K] (hF : IsFunField k F) (l : ℕ)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) (f0 : F) (D0 : HDiv k F) (hfD : IsDivOf k F f0 (l • D0))
    (hnp : ∀ u : F, u ^ l ≠ f0) (y : K) (hy : y ^ l = algebraMap F K f0)
    (hadj : IntermediateField.adjoin F {y} = ⊤) :
    IsFunField k K ∧ Nonempty (PadicSections.K.ClPerf_Cov k F K l f0) := by
  have hirr : Irreducible (X ^ l - C f0 : F[X]) := X_pow_sub_C_irreducible_of_prime hl hnp
  have hpos : 0 < l := hl.pos
  have : NeZero l := ⟨hl.ne_zero⟩
  have : NeZero (l : k) := ⟨hlk⟩
  have hmon : (X ^ l - C f0 : F[X]).Monic := monic_X_pow_sub_C _ hl.ne_zero
  have hroot : aeval y (X ^ l - C f0 : F[X]) = 0 := by simp [hy]
  have hint : IsIntegral F y := ⟨_, hmon, hroot⟩
  have hmin : minpoly F y = X ^ l - C f0 := (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hrk : Module.finrank F K = l := by
    rw [← IntermediateField.finrank_top', ← hadj, IntermediateField.adjoin.finrank hint, hmin,
      natDegree_X_pow_sub_C]
  have hfin : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [hrk]; exact hpos)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  have hζF : IsPrimitiveRoot (algebraMap k F ζ) l := hζ.map_of_injective (algebraMap k F).injective
  have hne : (primitiveRoots l F).Nonempty := ⟨_, (mem_primitiveRoots hpos).mpr hζF⟩
  have hs : IsSplittingField F K (X ^ l - C f0) := by
    have := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top (K := F) (L := K)
      (by rwa [hrk]) (by rwa [hrk]) hadj
    rwa [hrk] at this
  have hgal : IsGalois F K := isGalois_of_isSplittingField_X_pow_sub_C hne hirr K
  have hF' : IsFunField k K := PadicSections.H.isFunField_of_finiteDimensional₆ k F K hF
  have hdiv : PadicSections.H.OrderDivisibleEverywhere (K := k) l f0 :=
    PadicSections.K.exists_valuation_div_pow_eq_one₂ l f0 D0 hfD (PadicSections.V.CBaseT_base k F hF).2.1
  have hram := PadicSections.H.kummerCoverUnramifiedAlgClosed_of PadicSections.V.CBaseT_base k F K hF hF' l f0 y hpos hlk hy hadj hrk hdiv
  choose res hres using hram
  let σ := (autEquivZmod hirr K hζF).symm (Multiplicative.ofAdd ((1 : ℕ) : ZMod l))
  have hσ : σ y = (algebraMap k F ζ) ^ 1 • y := autEquivZmod_symm_apply_natCast hirr K hy hζF 1
  refine ⟨hF', ⟨⟨y, ζ, σ, hy, hadj, hrk, hfin, hgal, hζ, ?_, res, hres⟩⟩⟩
  rw [hσ, pow_one, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

end G
end PadicSections

end
