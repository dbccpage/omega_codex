import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Transcendence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.UniqueExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.GaussValuationEquality
open PadicSections.B PadicSections.V IsLocalRing PadicSections.G.GaussPlaceIntegrality

def gaussValueConstant {k : Type} [Field k] (u : ValuationSubring k) (P : k[X]) : k :=
  P.leadingCoeff * (P.roots.map fun r => if r ∈ u then 1 else r).prod

theorem val_eq {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k] (u : ValuationSubring k) (x : E)
    (B : ValuationSubring E) (hBu : ∀ c, algebraMap k E c ∈ B ↔ c ∈ u)
    (hBx : ∀ c ∈ u, B.valuation (x - algebraMap k E c) = 1) (P : k[X]) :
    B.valuation (aeval x P) = B.valuation (algebraMap k E (gaussValueConstant u P)) := by
  have hsplit : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hP : C P.leadingCoeff * (P.roots.map fun a => X - C a).prod = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit
  have hone : ∀ r : k, B.valuation (x - algebraMap k E r) = B.valuation (algebraMap k E (if r ∈ u then 1 else r)) := by
    intro r
    split_ifs with hr
    · rw [map_one, map_one]; exact hBx r hr
    · have hx1 : B.valuation x = 1 := by simpa using hBx 0 u.zero_mem
      have hr1 : 1 < B.valuation (algebraMap k E r) := by
        rw [← not_le, ValuationSubring.valuation_le_one_iff, hBu]; exact hr
      rw [sub_eq_neg_add, Valuation.map_add_eq_of_lt_left _ (by rw [hx1, Valuation.map_neg]; exact hr1),
        Valuation.map_neg]
  conv_lhs => rw [← hP]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, map_mul, map_multiset_prod, Multiset.map_map,
    gaussValueConstant, map_mul, map_multiset_prod, Multiset.map_map, map_mul, map_multiset_prod, Multiset.map_map]
  congr 1
  congr 1
  refine Multiset.map_congr rfl (fun r _ => ?_)
  simp only [Function.comp, map_sub, aeval_X, aeval_C]
  exact hone r

end PadicSections.G.GaussValuationEquality
