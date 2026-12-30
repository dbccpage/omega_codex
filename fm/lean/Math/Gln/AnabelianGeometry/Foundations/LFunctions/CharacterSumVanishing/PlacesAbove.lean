import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

namespace PadicSections
namespace G
namespace ValuationExtension

open B V

theorem comap_val_eq {K F : Type} [Field K] [Field F] (ι : K →+* F) (W : ValuationSubring F)
    (x y : K) : (W.comap ι).valuation x = (W.comap ι).valuation y ↔
      W.valuation (ι x) = W.valuation (ι y) := by
  have e : ((W.comap ι).valuation).IsEquiv (W.valuation.comap ι) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro z
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply,
      ValuationSubring.valuation_le_one_iff]
    exact ValuationSubring.mem_comap
  exact e.eq_iff

theorem const_mem {k F : Type} [Field k] [Finite k] [Field F] [Algebra (AlgebraicClosure k) F]
    (W : ValuationSubring F) (c : AlgebraicClosure k) :
    algebraMap (AlgebraicClosure k) F c ∈ W := by
  have hint : IsIntegral k c := Algebra.IsIntegral.isIntegral c
  have : FiniteDimensional k (IntermediateField.adjoin k {c}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin k {c}) := Module.finite_of_finite k
  letI : Fintype (IntermediateField.adjoin k {c}) := Fintype.ofFinite _
  have hpow : c ^ Fintype.card (IntermediateField.adjoin k {c}) = c := by
    have := FiniteField.pow_card (⟨c, IntermediateField.mem_adjoin_simple_self k c⟩ :
      IntermediateField.adjoin k {c})
    exact congrArg Subtype.val this
  have h2 : 2 ≤ Fintype.card (IntermediateField.adjoin k {c}) := Fintype.one_lt_card
  by_contra hc
  have hv : 1 < W.valuation (algebraMap (AlgebraicClosure k) F c) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hc
  have h3 := congrArg (fun z => W.valuation (algebraMap (AlgebraicClosure k) F z)) hpow
  simp only [map_pow] at h3
  set m := Fintype.card (IntermediateField.adjoin k {c})
  have h4 : W.valuation (algebraMap (AlgebraicClosure k) F c) <
      W.valuation (algebraMap (AlgebraicClosure k) F c) ^ m := by
    calc W.valuation (algebraMap (AlgebraicClosure k) F c)
        = W.valuation (algebraMap (AlgebraicClosure k) F c) ^ 1 := (pow_one _).symm
      _ < _ := pow_lt_pow_right₀ hv (by omega)
  rw [h3] at h4
  exact lt_irrefl _ h4

theorem exists_over {k K F : Type} [Field k] [Finite k] [Field K] [Algebra k K] [Field F]
    [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (hιk : ∀ a : k, ι (algebraMap k K a) =
      algebraMap (AlgebraicClosure k) F (algebraMap k (AlgebraicClosure k) a))
    (P : ValuationSubring K) (hP : P ∈ KummerReductionSourceData.PlacesOverSubfield (K := K) k) :
    ∃ W : HPlace (AlgebraicClosure k) F, W.1.comap ι = P := by
  letI : Algebra K F := ι.toAlgebra
  letI : Algebra k F := ((algebraMap (AlgebraicClosure k) F).comp
    (algebraMap k (AlgebraicClosure k))).toAlgebra
  haveI : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq (fun a => (hιk a).symm)
  obtain ⟨P', hP'⟩ := exists_place_comap_eq₅ (K := k) (F := K) (F' := F) ⟨P, hP.2, hP.1⟩
  exact ⟨⟨P'.1, fun c => const_mem P'.1 c, P'.2.2⟩, hP'⟩

end ValuationExtension
end G
end PadicSections
