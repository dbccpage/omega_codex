import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.ValuesAtDivisors
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V PadicSections.Z

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem divisorValue_nsmul [IsAlgClosed k] (hF : IsFunField k F) {f : F} {E : HDiv k F}
    (hf : ∀ V, E V ≠ 0 → V.1.valuation f = 1) (n : ℕ) : DivisorValue f (n • E) = DivisorValue f E ^ n := by
  induction n with
  | zero => simp [DivisorValue]
  | succ n ih =>
    rw [succ_nsmul, divisorValue_add hF (fun V hV => hf V (by
      intro h0; apply hV; rw [Finsupp.smul_apply, h0, smul_zero])) hf, ih, pow_succ]

theorem divisor_prod_zpow_eq_zpow_sum {c : k} (hc : c ≠ 0) (E : HDiv k F) :
    (E.prod fun _ n => c ^ n) = c ^ (E.sum fun _ n => n) := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => zpow_zero c) (fun _ a b => zpow_add₀ hc a b),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hf, hg, zpow_add₀ hc]
  | single a b => simp [Finsupp.prod_single_index, Finsupp.sum_single_index]

theorem divisor_sum_coeff_eq_deg [IsAlgClosed k] (hD1 : PlacesHaveDegreeOne.{u}) (hF : IsFunField k F)
    (E : HDiv k F) : (E.sum fun _ n => n) = E.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun V _ => by rw [hD1 k F hF V]; simp

theorem divisorValue_algebraMap_of_deg_eq_zero [IsAlgClosed k] (hD1 : PlacesHaveDegreeOne.{u}) (hF : IsFunField k F) {c : k}
    (hc : c ≠ 0) {E : HDiv k F} (hE : E.deg = 0) : DivisorValue (algebraMap k F c) E = 1 := by
  unfold DivisorValue
  have e : (E.prod fun V n => PlaceValue₂ V (algebraMap k F c) ^ n) = E.prod fun _ n => c ^ n :=
    Finsupp.prod_congr fun V _ => by rw [placeValue_algebraMap₃]
  rw [e, divisor_prod_zpow_eq_zpow_sum hc, divisor_sum_coeff_eq_deg hD1 hF, hE, zpow_zero]

theorem divisorValue_push_frobenius [IsAlgClosed k] (hF : IsFunField k F) {q : ℕ} (m : FrobeniusModel q k F)
    {f : F} {E : HDiv k F} (hf : ∀ V, E V ≠ 0 → f ∈ V.1) :
    DivisorValue (m.pi.σ f) (HDiv.push m.pi E) = DivisorValue f E ^ m.Q := by
  unfold DivisorValue HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.prod_mapDomain_index_inj (HPlace.push_injective _)]
  unfold Finsupp.prod
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun V hV => ?_
  rw [Finsupp.mem_support_iff] at hV
  dsimp only
  rw [placeValue_push_frobenius hF m V (hf V hV), ← zpow_natCast (PlaceValue₂ V f) m.Q, ← zpow_mul,
    ← zpow_natCast (PlaceValue₂ V f ^ E V) m.Q, ← zpow_mul, mul_comm]

theorem evaluation_divisorValue [IsAlgClosed k] (hF : IsFunField k F) {f : F} {E : HDiv k F}
    (hf : ∀ V, E V ≠ 0 → V.1.valuation f = 1) : IsValueOnDivisor f E (DivisorValue f E) :=
  ⟨fun V => PlaceValue₂ V f, fun V hV => by
    rw [Finsupp.mem_support_iff] at hV
    exact ⟨valuation_sub_placeValue_lt_one₃ hF V ((V.1.valuation_le_one_iff _).1 (hf V hV).le),
      placeValue_ne_zero_of_valuation_eq_one hF V (hf V hV)⟩, rfl⟩

theorem eq_divisorValue_of_evaluation {f : F} {E : HDiv k F} {z : k} (h : IsValueOnDivisor f E z) :
    z = DivisorValue f E := by
  obtain ⟨c, hc, rfl⟩ := h
  unfold DivisorValue
  exact Finsupp.prod_congr fun V hV => by rw [placeValue_eq_of_valuation_sub_lt_one₂ V (hc V hV).1]

theorem divisor_apply_eq_zero_of_disjoint_support {D E : HDiv k F} (h : Disjoint D.support E.support) {V : HPlace k F}
    (hV : E V ≠ 0) : D V = 0 := by
  by_contra hne
  exact (Finset.disjoint_right.1 h (Finsupp.mem_support_iff.2 hV)) (Finsupp.mem_support_iff.2 hne)

theorem divisorValue_weil_reciprocity (hWR : WeilReciprocity₂.{u}) [IsAlgClosed k] (hF : IsFunField k F)
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f h : F} {D E : HDiv k F} (hf0 : f ≠ 0)
    (hh0 : h ≠ 0) (hf : IsDivOf k F f D) (hh : IsDivOf k F h E)
    (hd : Disjoint D.support E.support) : DivisorValue f E = DivisorValue h D :=
  hWR k F hF f h D E hf0 hh0 hf hh hd _ _
    (evaluation_divisorValue hF fun V hV => valuation_eq_one_of_isDivOf_eq_zero (hU V) hf (divisor_apply_eq_zero_of_disjoint_support hd hV))
    (evaluation_divisorValue hF fun V hV => valuation_eq_one_of_isDivOf_eq_zero (hU V) hh (divisor_apply_eq_zero_of_disjoint_support hd.symm hV))

end O
end PadicSections
