import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.TeichmullerUnit

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

def ResidueCardDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ (y : K) (Fs : Finset X.k) (th : K), IsMonogenicModelData X.k y Fs th →
  ∀ (Kt : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K Kt →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
    ∀ v ∈ NonUnitPlacesOfTranslates X.k y Fs, Nat.card (IsLocalRing.ResidueField v) = qq X

theorem traceFormulaDifference_of_split (hP : PtSplit) (hD : ResidueCardDescent) (hR : R1) (hC : R1c) : TraceFormulaDifference := by
  intro p _ K _ X _ hX om hom y Fs th hMD hS Kt hfd hres Md hMd hTr Gu hGu hTrG
  have hres' := hD p K X hX y Fs th hMD Kt hfd hres
  obtain ⟨a, ha0, hsplit⟩ := hP p K X hX om y Fs th hMD hS hres'
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  letI : Fintype X.k := Fintype.ofFinite _
  obtain ⟨hR1, -, -⟩ := hR p X.k om
  have hW : WRing X om (TeichmullerWittSubring X.k om (qq X)) :=
    ⟨le_rfl, fun x => Subring.subset_closure (Or.inl ⟨x, trivial, rfl⟩), hR1.1, hR1.2⟩
  have hnorm : ∀ (κ : ℕ) (x : WittRingOfSource X om), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ →
      (p : WittRingOfSource X om) ^ κ ∣ x :=
    fun κ x h => ((hC p K X hX om hom (TeichmullerWittSubring X.k om (qq X)) hW).2.2.1 κ x).1 h
  have hTrG' : TraceFormulaOnWittModel X om (NonUnitPlacesOfTranslates X.k y Fs) Gu.toModel := hTrG
  have hq : qq X = Fintype.card X.k := Nat.card_eq_fintype_card
  have hf : ∀ (v : ValuationSubring K) (hv : v ∈ NonUnitPlacesOfTranslates X.k y Fs \ X.S) (d : LetterTuple X),
      (∏ i, a v i ^ (d i).val) ≠ 0 :=
    fun v hv d => Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ha0 v hv i)
  have key : ∀ (v : ValuationSubring K) (hv : v ∈ NonUnitPlacesOfTranslates X.k y Fs \ X.S) (u : List (LetterTuple X)),
      om.om (algebraMap X.k (AlgebraicClosure X.k) (∏ i, a v i ^ xu X u i)) =
        ((((u.map (fun d => TeichmullerUnitWitt om _ (hf v hv d))).prod : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) :
          PadicAlgCl p) := by
    intro v hv u
    rw [coe_prod_teichmuller_units]
    congr 2
    exact prod_pow_digit_sum_eq_prod_map _ hq _ u
  by_cases hfin : (NonUnitPlacesOfTranslates X.k y Fs \ X.S).Finite
  · letI : Fintype ↥(NonUnitPlacesOfTranslates X.k y Fs \ X.S) := hfin.fintype
    refine traceSum_eq_add_pointCharacters X om X.S (NonUnitPlacesOfTranslates X.k y Fs) Md Gu.toModel hTr hTrG' hnorm ↥(NonUnitPlacesOfTranslates X.k y Fs \ X.S)
      (fun P d => TeichmullerUnitWitt om _ (hf P.1 P.2 d)) (fun P d => teichmullerUnitWitt_pow om _ _) ?_
    intro u hu
    rw [show hx X (xu X u) = ∏ i, X.h i ^ xu X u i from rfl, hsplit u.length hu (xu X u)]
    congr 1
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [key P.1 P.2 u]
    rfl
  · refine traceSum_eq_add_pointCharacters X om X.S (NonUnitPlacesOfTranslates X.k y Fs) Md Gu.toModel hTr hTrG' hnorm Empty
      (fun P => P.elim) (fun P => P.elim) ?_
    intro u hu
    rw [show hx X (xu X u) = ∏ i, X.h i ^ xu X u i from rfl, hsplit u.length hu (xu X u)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, ZeroMemClass.coe_zero]
    congr 1
    apply finsum_mem_eq_zero_of_infinite
    rw [Set.inter_eq_left.mpr]
    · exact hfin
    · intro v hv
      rw [Function.mem_support]
      exact teichmullerMap_ne_zero om _ ((map_ne_zero _).mpr
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ha0 v hv i)))

end Hzk
end G
end PadicSections
