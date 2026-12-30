import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem teichmuller_algebraMap_mem (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (a : X.k) :
    om.om (algebraMap X.k (AlgebraicClosure X.k) a) ∈ TeichmullerWittSubring X.k om (qq X) := by
  haveI : Finite X.k := hX.1
  haveI := Fintype.ofFinite X.k
  apply Subring.subset_closure
  right
  refine ⟨algebraMap X.k (AlgebraicClosure X.k) a, ?_, rfl⟩
  show _ ^ qq X = _
  rw [← map_pow, qq, Nat.card_eq_fintype_card, FiniteField.pow_card]

def TeichmullerLiftWitt (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (a : X.k) : WittRingOfSource X om :=
  ⟨_, teichmuller_algebraMap_mem X hX om a⟩

theorem isUnit_teichmullerLiftWitt (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (a : X.k) (ha : a ≠ 0) :
    IsUnit (TeichmullerLiftWitt X hX om a) := by
  obtain ⟨n, hn, h⟩ := om.root (algebraMap X.k (AlgebraicClosure X.k) a)
    ((map_ne_zero _).mpr ha)
  have hp := (Fact.out : p.Prime).one_lt
  have hm : 1 ≤ p ^ n - 1 := by
    have : p ≤ p ^ n := Nat.le_self_pow (by omega) p
    omega
  have h1 : (TeichmullerLiftWitt X hX om a) ^ (p ^ n - 1) = 1 := Subtype.ext (by simpa [TeichmullerLiftWitt] using h)
  refine isUnit_iff_exists_inv.mpr ⟨(TeichmullerLiftWitt X hX om a) ^ (p ^ n - 1 - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hm, h1]

def TeichmullerRootPolynomial (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (Fs : Finset X.k) :
    Polynomial (Wkk X om κ) :=
  ∏ a ∈ Fs, (Polynomial.X - Polynomial.C (Ideal.Quotient.mk _ (TeichmullerLiftWitt X hX om a)))

theorem teichmullerRootPolynomial_monic (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (Fs : Finset X.k) :
    (TeichmullerRootPolynomial X hX om κ Fs).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

theorem isUnit_teichmullerRootPolynomial_coeff_zero (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (Fs : Finset X.k)
    (h0 : (0 : X.k) ∉ Fs) : IsUnit ((TeichmullerRootPolynomial X hX om κ Fs).coeff 0) := by
  rw [TeichmullerRootPolynomial, Polynomial.coeff_zero_prod]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun a ha => ?_)
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  exact ((isUnit_teichmullerLiftWitt X hX om a ha0).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}))).neg

theorem map_eval_teichmullerRootPolynomial (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (Fs : Finset X.k)
    {A E : Type} [CommRing A] [Algebra (Wkk X om κ) A] [Field E] [Algebra X.k E] (g : A →+* E)
    (hg : ∀ a ∈ Fs, g (algebraMap (Wkk X om κ) A (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})
      (TeichmullerLiftWitt X hX om a))) = algebraMap X.k E a)
    (y : A) : g (((TeichmullerRootPolynomial X hX om κ Fs).map (algebraMap _ A)).eval y) =
      ∏ a ∈ Fs, (g y - algebraMap X.k E a) := by
  rw [TeichmullerRootPolynomial, Polynomial.map_prod, Polynomial.eval_prod, map_prod]
  refine Finset.prod_congr rfl fun a ha => ?_
  simp [hg a ha]

theorem mem_cuspPlaces_of_valuation_prod_lt_one (k : Type) [Field k] [Finite k] {E : Type} [Field E] [Algebra k E]
    (yt : E) (Fs : Finset k) (v : ValuationSubring E) (hv : v ≠ ⊤)
    (h : v.valuation (∏ a ∈ Fs, (yt - algebraMap k E a)) < 1) : v ∈ NonUnitPlacesOfTranslates k yt Fs := by
  haveI := Fintype.ofFinite k
  refine ⟨⟨hv, fun x => ?_⟩, Or.inr ?_⟩
  · rw [← ValuationSubring.valuation_le_one_iff]
    by_contra hlt
    push Not at hlt
    have hq : 1 < Fintype.card k := Fintype.one_lt_card
    have h1 := one_lt_pow₀ hlt (show Fintype.card k - 1 ≠ 0 by omega)
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero] at hlt; exact absurd hlt (not_lt.mpr zero_le)
    · rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one, map_one] at h1
      exact lt_irrefl _ h1
  · by_contra hc
    push Not at hc
    rw [map_prod, Finset.prod_eq_one (fun a ha => hc a ha)] at h
    exact lt_irrefl _ h

end Hzk
end G
end PadicSections
