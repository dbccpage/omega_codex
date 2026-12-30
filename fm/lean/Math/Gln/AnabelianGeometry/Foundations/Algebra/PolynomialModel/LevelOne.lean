import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.CoefficientRing
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData Polynomial

theorem letterOperator_one_eq_contractLetter {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (S : Src K) (hS : SrcAx p S)
    (om : TeichmullerMapData S.k p) (d : SiV S) (x : (BaseWittLevelRing S om 1)[X]) :
    TVk S om 1 d x = ContractLetter (qq S) (d 0).val (d 1).val (d 2).val (cK S om 1) x := by
  have h3 := (teichmullerOfParam_pow_eq_and_ne S hS om).1
  have hqv : positiveFieldSize S = qq S := by unfold positiveFieldSize; omega
  show contract (positiveFieldSize S) (ThreePointPowerPolynomial S om 1 d * x) = _
  unfold ThreePointPowerPolynomial ContractLetter
  rw [hqv, Nat.sub_self, pow_zero]
  simp only [pow_one, map_one]

theorem polynomialModelLevelOne_holds : PolynomialModelLevelOne := by
  intro p _ K _ S hS om _
  haveI := nontrivial_Wv_one S hS om
  have h := coefficientRingHypotheses_baseWittLevelRing S hS om
  have hT : ∀ (d : SiV S) (x : (BaseWittLevelRing S om 1)[X]),
      (fun d => (TargetPolynomialModel S om).T d 1 : SiV S → Module.End (BaseWittLevelRing S om 1) (BaseWittLevelRing S om 1)[X]) d x =
        ContractLetter (qq S) (d 0).val (d 1).val (d 2).val (cK S om 1) x :=
    fun d x => letterOperator_one_eq_contractLetter S hS om d x
  have hL : (TargetPolynomialModel S om).L 1 = degreeLT (BaseWittLevelRing S om 1) 4 := by
    show degreeLT _ (3 * qq S ^ (1 - 1) + 1) = _
    norm_num
  refine ⟨SpanXXSq (BaseWittLevelRing S om 1), ?_, finrank_spanXXSq, letter_mapsTo_spanXXSq _ h hT, fun d hd => letter_bijOn_spanXXSq _ h hT d hd,
    fun u _ hu => exists_mem_spanXXSq_word_apply_ne_zero _ h hT u hu, ?_, ?_⟩
  · rw [hL]; exact spanXXSq_le_degreeLT_four
  · obtain ⟨u, hu0, hu, hr⟩ := exists_word_finrank_stablePart_eq_one _ h hT
    refine ⟨u, hu0, hu, ?_⟩
    unfold TruncatedWittModel.StabOn
    rw [hL]
    exact hr
  · obtain ⟨u, hu0, hu, hr⟩ := exists_word_stablePart_eq_span_X_X_sq _ h hT
    refine ⟨u, hu0, hu, ?_⟩
    unfold TruncatedWittModel.StabOn
    rw [hL]
    exact hr

end Hzk
end G
end PadicSections
