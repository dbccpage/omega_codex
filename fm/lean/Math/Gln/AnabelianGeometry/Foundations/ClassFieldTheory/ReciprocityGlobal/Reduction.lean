import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.ValuationUnits
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem constantExtensionPlaceOver_unique {p : ℕ} {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {x x' : B.HPlace ka K}
    {P : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))}
    (h : constantExtensionPlaceOver x P.1) (h' : constantExtensionPlaceOver x' P.1) : x = x' :=
  Subtype.ext (by ext a; exact (h a).symm.trans (h' a))

theorem divisor_apply_eq_zero_of_valuation_eq_one₃ {k F : Type} [Field k] [Field F] [Algebra k F] (hF : B.IsFunField k F)
    {f : F} {U : B.HDiv k F} (hU : B.IsDivOf k F f U) {P : B.HPlace k F}
    (hP : P.1.valuation f = 1) : U P = 0 := by
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF P
  have h2 := hU P t ht
  rw [hP] at h2
  have hne := B.Voc_unif_ne_zero P ht
  exact zpow_right_injective₀ (zero_lt_iff.2 hne) ht.1.ne
    (show _ = _ by simp only []; rw [← h2, zpow_zero])

theorem frobeniusQuotientWeilReciprocity_of (hDiv : ConstantExtensionDivisorMultiplicity) (hUn : FrobeniusQuotientIsUnit) (hRec : FrobeniusQuotientDivisorValueOne) :
    FrobeniusQuotientWeilReciprocity := by
  intro p hp ka K _ _ _ _ _ hK M et hin n hn hpn het ph hph y hy hyn hyg u hu a D ha hD haM hyD T hT c hc
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ (ka := ka) hp hK
  haveI := hAC
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : ph y = 0 := by rw [← hu, h0]; simp
    exact hy (by simpa using h1)
  have hA0 : (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) ≠ 0 := by
    intro h0
    apply ha
    have h1 : algebraMap K (Cl K) a = 0 := congrArg Subtype.val h0
    simpa using h1
  obtain ⟨U, hU⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ hF hu0
  obtain ⟨E, hE, hEs, hEv⟩ := hDiv p hp ka K hK a D ha hD T hT
  have hunit : ∀ x ∈ D.support, ∀ P ∈ T x, P.1.valuation u = 1 := fun x hx P hP =>
    hUn p hp ka K hK ph hph y hy u hu x (fun w hw hwx => hyD w hw ⟨x, hx, hwx⟩) P ((hT x hx P).1 hP)
  have hdisj : Disjoint U.support E.support := by
    rw [Finset.disjoint_left]
    intro P hPU hPE
    obtain ⟨x, hx, hPx⟩ := hEs P hPE
    exact (Finsupp.mem_support_iff.1 hPU) (divisor_apply_eq_zero_of_valuation_eq_one₃ hF hU (hunit x hx P hPx))
  have hEvA := hRec p hp ka K hK M et hin n hn hpn het ph hph y hy hyn hyg u hu a D ha hD haM hyD U hU
  have hEvU : PadicSections.V.IsValueOnDivisor u E (E.prod fun P m => c P ^ m) := by
    refine ⟨c, fun P hP => ?_, rfl⟩
    obtain ⟨x, hx, hPx⟩ := hEs P hP
    refine ⟨hc x hx P hPx, fun h0 => ?_⟩
    have h1 := hc x hx P hPx
    unfold PadicSections.V.IsValueAtPlace at h1
    rw [h0, map_zero, sub_zero, hunit x hx P hPx] at h1
    exact lt_irrefl _ h1
  have hz1 := PadicSections.K.weil_reciprocity_algClosed _ _ hF u _ U E hu0 hA0 hU hE hdisj _ 1 hEvU hEvA
  have hsupp : E.support = D.support.biUnion T := by
    ext P
    simp only [Finset.mem_biUnion]
    constructor
    · intro hP; exact hEs P hP
    · rintro ⟨x, hx, hPx⟩
      rw [Finsupp.mem_support_iff, hEv x hx P hPx]
      exact Finsupp.mem_support_iff.1 hx
  have hpw : (D.support : Set (B.HPlace ka K)).PairwiseDisjoint T := by
    intro x hx x' hx' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    exact hne (constantExtensionPlaceOver_unique ((hT x hx P).1 h1) ((hT x' hx' P).1 h2))
  have hzprod : (E.prod fun P m => c P ^ m) = ∏ x ∈ D.support, (∏ P ∈ T x, c P) ^ D x := by
    rw [Finsupp.prod, hsupp, Finset.prod_biUnion hpw]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun P hP => by rw [hEv x hx P hP]
  have h3 := congrArg (fun t : ClosureConstantField (K := K) p => (t : Cl K)) (hzprod.symm.trans hz1)
  have h4 : ∀ x : B.HPlace ka K, (((∏ P ∈ T x, c P) ^ D x : ClosureConstantField (K := K) p) : Cl K) =
      (∏ P ∈ T x, (c P : Cl K)) ^ D x := fun x => by
    have e := map_zpow₀ (ClosureConstantField (K := K) p).subtype (∏ P ∈ T x, c P) (D x)
    rw [map_prod] at e
    exact e
  simp only [SubmonoidClass.coe_finsetProd, h4] at h3
  simpa using h3

end FunctionFieldLFunctionRoots
end G
end PadicSections
