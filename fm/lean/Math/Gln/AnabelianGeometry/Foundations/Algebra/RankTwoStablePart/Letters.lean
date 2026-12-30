import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.CoefficientRing

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem exists_qq_eq_prime_pow (X : Src K) (hX : SrcAx p X) : ∃ f : ℕ, 1 ≤ f ∧ qq X = p ^ f := by
  have hfin : Finite X.k := hX.1
  have hchk := hX.2.1
  letI : Fintype X.k := Fintype.ofFinite X.k
  obtain ⟨n, _, hn⟩ := FiniteField.card X.k p
  exact ⟨n, n.pos, by show Nat.card X.k = _; rw [Nat.card_eq_fintype_card, hn]⟩

theorem polyModelLetter_q3 (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) : 3 ≤ qq X :=
  (teichmullerOfParam_pow_eq_and_ne X hX om).1

theorem cK_pow_qq (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) :
    cK X om κ ^ qq X = cK X om κ := by
  obtain ⟨_, hzq, _⟩ := teichmullerOfParam_pow_eq_and_ne X hX om
  have hcq : (cT X om) ^ qq X = cT X om := Subtype.ext (by simpa [cT] using hzq)
  unfold cK; rw [← map_pow, hcq]

theorem prime_pow_kappa_eq_zero_Wv (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) : ((p : ℕ) : BaseWittLevelRing X om κ) ^ κ = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  exact Ideal.mem_span_singleton_self _

theorem qv_eq_qq_of_srcAx (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) : positiveFieldSize X = qq X := by
  have := polyModelLetter_q3 X hX om
  unfold positiveFieldSize; omega

theorem polyModel_letter_eq_contract (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (d : SiV X) (κ : ℕ)
    (P : (BaseWittLevelRing X om κ)[X]) :
    (TargetPolynomialModel X om).T d κ P = contract (qq X) (ThreePointPowerPolynomial X om κ d * P) := by
  show contract (positiveFieldSize X) _ = _
  rw [qv_eq_qq_of_srcAx X hX om]

theorem mem_level_iff_degree_lt (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (P : (BaseWittLevelRing X om κ)[X]) :
    P ∈ (TargetPolynomialModel X om).L κ ↔ P.degree < (3 * qq X ^ (κ - 1) + 1 : ℕ) :=
  Polynomial.mem_degreeLT

def LetterOfDigits (X : Src K) (h : 3 ≤ qq X) (a b e : ℕ) (ha : a < qq X) (hb : b < qq X) (he : e < qq X) :
    SiV X := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨e, he⟩]

def LetterAlpha (X : Src K) (h : 3 ≤ qq X) : SiV X :=
  LetterOfDigits X h (qq X - 1) 1 (qq X - 1) (by omega) (by omega) (by omega)
def LetterBeta (X : Src K) (h : 3 ≤ qq X) : SiV X :=
  LetterOfDigits X h 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
def LetterGamma (X : Src K) (h : 3 ≤ qq X) : SiV X :=
  LetterOfDigits X h (qq X - 1) (qq X - 1) 1 (by omega) (by omega) (by omega)

theorem letterAlpha_mem (X : Src K) (h : 3 ≤ qq X) : LetterAlpha X h ∈ GapLetters X := by
  left; simp [LetterAlpha, LetterOfDigits]
theorem letterBeta_mem (X : Src K) (h : 3 ≤ qq X) : LetterBeta X h ∈ GapLetters X := by
  right; left; simp [LetterBeta, LetterOfDigits]
theorem letterGamma_mem (X : Src K) (h : 3 ≤ qq X) : LetterGamma X h ∈ GapLetters X := by
  right; right; left; simp [LetterGamma, LetterOfDigits]

theorem letterOfDigits_val (X : Src K) (h : 3 ≤ qq X) (a b e : ℕ) (ha : a < qq X) (hb : b < qq X) (he : e < qq X) :
    ((LetterOfDigits X h a b e ha hb he) 0).val = a ∧ ((LetterOfDigits X h a b e ha hb he) 1).val = b ∧
      ((LetterOfDigits X h a b e ha hb he) 2).val = e := by
  simp [LetterOfDigits]

theorem word_apply_mem_level {W : Type} [CommRing W] {pp : W} {Sg : Type} (Md : TruncatedWittModel.Model W pp Sg)
    (hL : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ := by
  unfold TruncatedWittModel.Model.ModelWordOperator
  induction u using List.reverseRecOn with
  | nil => intro x hx; exact hx
  | append_singleton u d ih =>
    intro x hx
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Module.End.mul_apply]
    exact hL d κ _ (ih x hx)

end Hzk
end G
end PadicSections
