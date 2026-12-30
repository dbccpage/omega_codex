import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.FrobeniusLift

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def LetterPolynomial (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) : (BaseWittLevelRing X om κ)[X] :=
  Polynomial.X ^ (d 0).val * (Polynomial.X - 1) ^ (d 1).val * (Polynomial.X - C (cK X om κ)) ^ (d 2).val

theorem HV_eq_letterPolynomial_pow (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) :
    ThreePointPowerPolynomial X om κ d = LetterPolynomial X om κ d ^ (qq X ^ (κ - 1)) := rfl

theorem exists_q_eq_prime_pow (X : Src K) (hX : SrcAx p X) : ∃ f, 1 ≤ f ∧ qq X = p ^ f := by
  obtain ⟨hfin, hchar, -⟩ := hX
  have := Fintype.ofFinite X.k
  obtain ⟨n, -, hn⟩ := FiniteField.card X.k p
  exact ⟨n, n.pos, by rw [qq, Nat.card_eq_fintype_card, hn]⟩

theorem two_le_baseField_card (X : Src K) (hX : SrcAx p X) : 2 ≤ qq X := by
  obtain ⟨f, hf, hq⟩ := exists_q_eq_prime_pow X hX
  rw [hq]
  exact le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)

theorem qv_eq_qq (X : Src K) (hX : SrcAx p X) : positiveFieldSize X = qq X := by
  have := two_le_baseField_card X hX
  unfold positiveFieldSize; omega

theorem teichmullerMap_map_pow {k : Type} [Field k] (om : TeichmullerMapData k p) (x : AlgebraicClosure k) (n : ℕ) :
    om.om (x ^ n) = om.om x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have h := om.mul 1 1
    rw [mul_one] at h
    obtain ⟨m, hm, hr⟩ := om.root 1 one_ne_zero
    have hu : IsUnit (om.om 1) := by
      refine isUnit_iff_exists_inv.mpr ⟨om.om 1 ^ (p ^ m - 1 - 1), ?_⟩
      rw [← pow_succ']
      have : p ^ m - 1 - 1 + 1 = p ^ m - 1 := by
        have : 2 ≤ p ^ m := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
        omega
      rw [this, hr]
    exact hu.mul_left_cancel (by rw [mul_one]; exact h.symm)
  | succ n ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem teichmuller_param_pow_card (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    (cT X om) ^ (qq X) = cT X om := by
  obtain ⟨hfin, hchar, -⟩ := hX
  have := Fintype.ofFinite X.k
  apply Subtype.ext
  simp only [cT, SubmonoidClass.coe_pow]
  rw [← teichmullerMap_map_pow, ← map_pow, qq, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem teichmullerParam_pow_q (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) :
    (cK X om κ) ^ (qq X) = cK X om κ := by
  rw [cK, ← map_pow, teichmuller_param_pow_card X hX om]

end Hzk
end G
end PadicSections

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem frobenius_prime_dvd_letterPolynomial_pow_sub_expand (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) :
    (p : (BaseWittLevelRing X om κ)[X]) ∣ LetterPolynomial X om κ d ^ (qq X) - expand _ (qq X) (LetterPolynomial X om κ d) := by
  have hck := teichmullerParam_pow_q X hX om κ
  obtain ⟨f, hf, hq⟩ := exists_q_eq_prime_pow X hX
  have hp := (Fact.out : p.Prime)
  rw [hq] at hck ⊢
  have h1 := frob_lin p f hp hf (1 : BaseWittLevelRing X om κ) (one_pow _)
  rw [C_1] at h1
  have h2 := frob_lin p f hp hf (cK X om κ) hck
  exact dvd_mul_pow_sub_expand_for_frobenius _ _ _ _ (dvd_mul_pow_sub_expand_for_frobenius _ _ _ _ (dvd_pow_pow_sub_expand_for_frobenius _ _ _ (dvd_X_pow_sub_expand_for_frobenius _ _) _)
    (dvd_pow_pow_sub_expand_for_frobenius _ _ _ h1 _)) (dvd_pow_pow_sub_expand_for_frobenius _ _ _ h2 _)

theorem letterPolynomial_pow_eq_expand_add_prime_pow_mul (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (hκ : 1 ≤ κ) (d : SiV X) :
    ∃ E : (BaseWittLevelRing X om (κ + 1))[X], ThreePointPowerPolynomial X om (κ + 1) d =
      expand _ (qq X) (LetterPolynomial X om (κ + 1) d ^ (qq X ^ (κ - 1))) +
        C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (κ + 1)}) ((p : W0 X om) ^ κ)) * E := by
  obtain ⟨f, hf, hq⟩ := exists_q_eq_prime_pow X hX
  have hfr := frobenius_prime_dvd_letterPolynomial_pow_sub_expand X hX om (κ + 1) d
  rw [hq] at hfr
  have h := frobenius_prime_pow_dvd_pow_sub_expand_pow p f (κ - 1) _ hfr
  have hle : κ ≤ f * (κ - 1) + 1 := by
    have : κ - 1 ≤ f * (κ - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 := dvd_trans (pow_dvd_pow (p : (BaseWittLevelRing X om (κ + 1))[X]) hle) h
  obtain ⟨E, hE⟩ := h2
  refine ⟨E, ?_⟩
  rw [HV_eq_letterPolynomial_pow, hq, show κ + 1 - 1 = κ - 1 + 1 by omega]
  rw [sub_eq_iff_eq_add'] at hE
  rw [hE]
  simp only [map_pow, map_natCast]

theorem map_red_letterPolynomial (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) :
    (LetterPolynomial X om (κ + 1) d).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) κ) = LetterPolynomial X om κ d := by
  simp [LetterPolynomial, Polynomial.map_mul, Polynomial.map_pow, cK, TruncatedWittModel.red, Ideal.Quotient.factor_mk]

end Hzk
end G
end PadicSections
