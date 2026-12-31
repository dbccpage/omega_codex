import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.Main
import Gln.AnabelianGeometry.Foundations.Curves.FibreOfPlace.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Specialization
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Additivity
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

section E4G
variable {κ : Type} [Field κ]

theorem odd_nsmul_twoTorsion_eq_self {a : κ} {P : Pt a} {x : κ} (h : HasAffineCoordinates₂ P x 0) (l : ℕ) (hl : Odd l) : l • P = P := by
  have hneg : -P = P := point_eq_of_coords_eq₂ (by simpa using coords_neg h) h
  have h2 : P + P = 0 := by
    have := neg_add_cancel P
    rwa [hneg] at this
  obtain ⟨k, rfl⟩ := hl
  rw [add_smul, one_smul, mul_comm, mul_smul, two_smul, h2, smul_zero, zero_add]

theorem nsmul_injective_of_no_torsion {a : κ} {l : ℕ} (htor : ∀ P : Pt a, l • P = 0 → P = 0) {P P' : Pt a} (h : l • P = l • P') :
    P = P' := sub_eq_zero.1 (htor _ (by rw [smul_sub, h, sub_self]))

theorem genericPoint_nsmul_eq_frobenius_sq (hPG : H.DegreeParallelogramLaw) {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) [IsAlgClosed κ] [CharP κ l] {a : κ}
    (ha : IsLegendreParameter a) (htor : ∀ P : Pt a, l • P = 0 → P = 0) {F : Type} [Field F] [Algebra κ F] {u₀ : PtL a F}
    (hG : H.IsGenericLegendrePoint a u₀) : a ^ l ^ 2 = a ∧ ∃ ε : ℤˣ, ∀ x y, HasAffineCoordinates₂ u₀ x y → HasAffineCoordinates₂ (((ε : ℤ) * l) • u₀) (x ^ l ^ 2) (y ^ l ^ 2) := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hF : IsFunField κ F := hG.1
  haveI : CharP F l := charP_of_injective_algebraMap (algebraMap κ F).injective l
  have hlo : Odd l := hl.odd_of_ne_two hl2
  have hE3 : E3 := divisorPullback_holds H.Cl_holds E1_holds (E2_of E1_holds fibreOfPlace_holds H.pointMapFibreStatement_holds)
  obtain ⟨hNc0, hbij, hPb0, -⟩ := (H.genericPointStatement₄_holds κ a ha).2 F u₀ hG
  obtain ⟨x₀, y₀, ⟨hn0, hu0⟩, -⟩ := hG.2
  have h20 : (2 : κ) ≠ 0 := ha.1
  have nT : ∀ t : κ, t * (t - 1) * (t - a) = 0 → (LegendreAffineCurve a).Nonsingular t 0 := fun t ht =>
    legendre_nonsingular_of_equation₂ h20 ha.2.1 ha.2.2 (by rw [ht]; ring)
  set T₀ : Pt a := .some 0 0 (nT 0 (by ring))
  set T₁ : Pt a := .some 1 0 (nT 1 (by ring))
  set Ta : Pt a := .some a 0 (nT a (by ring))
  obtain ⟨QO, hQO⟩ := hbij.2 0
  obtain ⟨Q₀, hQ₀⟩ := hbij.2 T₀
  obtain ⟨Q₁, hQ₁⟩ := hbij.2 T₁
  obtain ⟨Qa, hQa⟩ := hbij.2 Ta
  set u : PtL a F := l • u₀ with hudef
  have hvpu : ∀ Q, vp a u Q = l • vp a u₀ Q := fun Q => by
    obtain ⟨ψ, hψ⟩ := LtL_E2_A.exists_addMonoidHom_pointValue a hF E1_holds ha Q
    rw [← hψ, ← hψ, hudef, map_nsmul]
  have exists_place_above₆ : ∀ (P : Pt a) (Q₂ : HPlace κ F), vp a u₀ Q₂ = P → l • P = P → ∀ Q, vp a u Q = P ↔ Q = Q₂ := by
    intro P Q₂ hQ₂ hlP Q
    rw [hvpu]
    constructor
    · intro h; exact hbij.1 (by rw [hQ₂]; exact nsmul_injective_of_no_torsion htor (h.trans hlP.symm))
    · rintro rfl; rw [hQ₂, hlP]
  have hT0 : l • T₀ = T₀ := odd_nsmul_twoTorsion_eq_self ⟨_, rfl⟩ l hlo
  have hT1 : l • T₁ = T₁ := odd_nsmul_twoTorsion_eq_self ⟨_, rfl⟩ l hlo
  have hTa : l • Ta = Ta := odd_nsmul_twoTorsion_eq_self ⟨_, rfl⟩ l hlo
  have hfO := exists_place_above₆ 0 QO hQO (smul_zero _)
  have hf₀ := exists_place_above₆ T₀ Q₀ hQ₀ hT0
  have hNcu : IsNonconstantPoint a u := by
    rintro ⟨P, hP⟩
    have e1 := hvpu QO
    have e2 := hvpu Q₀
    rw [← hP, LtL_E2_A.pointValue_constPoint] at e1 e2
    rw [hQO, smul_zero] at e1
    rw [hQ₀, hT0] at e2
    exact ne_zero_of_coords (⟨_, rfl⟩ : HasAffineCoordinates₂ T₀ 0 0) (e2.symm.trans e1)
  obtain ⟨X, Y, hXY⟩ : ∃ X Y, HasAffineCoordinates₂ u X Y := by
    by_contra h
    apply hNcu
    exact ⟨0, by rw [ct_zero₂, eq_zero_of_not_exists_coords u h]⟩
  have hE3u := hE3 κ F a hF ha u hNcu
  have hE3v := hE3 κ F a hF ha u₀ hNc0
  obtain ⟨E₀, hE₀⟩ := (hE3u.1 0).exists
  obtain ⟨ET, hET⟩ := (hE3u.1 T₀).exists
  have hE₀s := isPointPullback_eq_single hE₀ hfO
  have hETs := isPointPullback_eq_single hET hf₀
  have hP0O : IsPointPullback a u₀ 0 (Finsupp.single QO 1) := by have := hPb0 QO; rwa [hQO] at this
  have hP0T : IsPointPullback a u₀ T₀ (Finsupp.single Q₀ 1) := by have := hPb0 Q₀; rwa [hQ₀] at this
  have hnegT : T₀ = -T₀ := (point_eq_of_coords_eq₂ (by simpa using coords_neg (⟨_, rfl⟩ : HasAffineCoordinates₂ T₀ 0 0)) ⟨_, rfl⟩).symm
  have h2T : T₀ + T₀ = 0 := by nth_rewrite 2 [hnegT]; exact add_neg_cancel T₀
  have hTT' : -(T₀ + T₀) = (0 : Pt a) := by rw [h2T, neg_zero]
  have hDu := ((hE3u.2.2.2 X Y 0 0 T₀ T₀ ET ET E₀ E₀ hXY hET hET (by rw [hTT']; exact hE₀) hE₀ 0 0 0 0
    ⟨_, rfl⟩ ⟨_, rfl⟩).1 hnegT)
  have hDv := ((hE3v.2.2.2 x₀ y₀ 0 0 T₀ T₀ _ _ _ _ ⟨hn0, hu0⟩ hP0T hP0T (by rw [hTT']; exact hP0O) hP0O 0 0 0 0
    ⟨_, rfl⟩ ⟨_, rfl⟩).1 hnegT)
  rw [map_zero, sub_zero] at hDu hDv
  have hdegD : ∀ A B C : HDiv κ F, HDiv.deg (A + B - 2 • C) = HDiv.deg A + HDiv.deg B - 2 * HDiv.deg C := by
    intro A B C
    change degHom κ F (A + B - 2 • C) = degHom κ F A + degHom κ F B - 2 * degHom κ F C
    rw [map_sub, map_add, map_nsmul, nsmul_eq_mul]; push_cast; ring
  have hdgu : H.dg a u = E₀ QO := by
    unfold H.dg; rw [if_pos hNcu]
    have e : epsilon (IsPointPullback a u 0) = E₀ := (hE3u.1 0).unique (epsilon_spec ⟨E₀, hE₀⟩) hE₀
    rw [e, hE₀s, divisorDeg_single hF, Finsupp.single_eq_same]
  have hdgv : H.dg a u₀ = 1 := by
    unfold H.dg; rw [if_pos hNc0]
    have e : epsilon (IsPointPullback a u₀ 0) = Finsupp.single QO 1 := (hE3v.1 0).unique (epsilon_spec ⟨_, hP0O⟩) hP0O
    rw [e, divisorDeg_single hF]
  have hm : E₀ QO = (l : ℤ) ^ 2 := by
    rw [← hdgu, hudef, pointDegree_nsmul hPG hF ha, hdgv, mul_one]
  have hm' : ET Q₀ = (l : ℤ) ^ 2 := by
    have h := deg_principalDivisor_eq_zero hF hDu
    rw [hdegD, hETs, hE₀s, divisorDeg_single hF, divisorDeg_single hF, hm] at h
    linarith
  have hx0 : x₀ ≠ 0 := hDv.1
  have hpt : ∀ V : HPlace κ F, (ET + ET - 2 • E₀) V = ((l : ℤ) ^ 2) *
      ((Finsupp.single Q₀ 1 + Finsupp.single Q₀ 1 - 2 • Finsupp.single QO 1 : HDiv κ F) V) := by
    intro V
    rw [hETs, hE₀s, hm, hm']
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdiv0 : IsDivOf κ F (X / x₀ ^ l ^ 2) 0 := by
    intro V t ht
    have htn := Voc_unif_ne_zero V ht
    rw [map_div₀, map_pow, hDu.2 V t ht, hDv.2 V t ht, hpt V, Finsupp.coe_zero, Pi.zero_apply, zpow_zero,
      zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    push_cast
    rw [mul_comm, div_self (zpow_ne_zero _ htn)]
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isDivOf_zero₂ hF hdiv0
  have hXc : X = algebraMap κ F c * x₀ ^ l ^ 2 := by
    rw [← hc, div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
  have hvu1 := (value_coords_of_pointValue (nT 1 (by ring)) (by rw [hvpu, hQ₁, hT1]) hXY).1
  have hvua := (value_coords_of_pointValue (nT a (by ring)) (by rw [hvpu, hQa, hTa]) hXY).1
  have hv01 := (value_coords_of_pointValue (nT 1 (by ring)) hQ₁ ⟨hn0, hu0⟩).1
  have hv0a := (value_coords_of_pointValue (nT a (by ring)) hQa ⟨hn0, hu0⟩).1
  have hc1 : c = 1 := by
    have h := LtL_E2_A.val_mul Q₁ (LtL_E2_A.val_cst Q₁ c) (place_value_pow hv01 (l ^ 2))
    rw [← hXc] at h
    have := LtL_E2_A.val_unique Q₁ hvu1 h
    rw [one_pow, mul_one] at this
    exact this.symm
  have haq : a ^ l ^ 2 = a := by
    have h := LtL_E2_A.val_mul Qa (LtL_E2_A.val_cst Qa c) (place_value_pow hv0a (l ^ 2))
    rw [← hXc, hc1, one_mul] at h
    exact (LtL_E2_A.val_unique Qa hvua h).symm
  rw [hc1, map_one, one_mul] at hXc
  refine ⟨haq, ?_⟩
  have eY := legendre_equation_of_coords hXY
  have e0 := legendre_equation_of_coords (⟨hn0, hu0⟩ : HasAffineCoordinates₂ u₀ x₀ y₀)
  have haF : (algebraMap κ F a) ^ l ^ 2 = algebraMap κ F a := by rw [← map_pow, haq]
  have e0q : (y₀ ^ l ^ 2) ^ 2 = x₀ ^ l ^ 2 * (x₀ ^ l ^ 2 - 1) * (x₀ ^ l ^ 2 - algebraMap κ F a) := by
    rw [show (y₀ ^ l ^ 2) ^ 2 = (y₀ ^ 2) ^ l ^ 2 by ring, e0, mul_pow, mul_pow, sub_pow_char_pow, sub_pow_char_pow,
      one_pow, haF]
  have hY2 : Y ^ 2 = (y₀ ^ l ^ 2) ^ 2 := by rw [eY, hXc, e0q]
  have hfac : (Y - y₀ ^ l ^ 2) * (Y + y₀ ^ l ^ 2) = 0 := by linear_combination hY2
  have hcoord : ∀ x y, HasAffineCoordinates₂ u₀ x y → x = x₀ ∧ y = y₀ := fun x y h => coords_unique₂ h ⟨hn0, hu0⟩
  rcases mul_eq_zero.1 hfac with h | h
  · refine ⟨1, fun x y hc0 => ?_⟩
    obtain ⟨rfl, rfl⟩ := hcoord x y hc0
    rw [Units.val_one, one_mul, natCast_zsmul, ← hudef, ← hXc, ← sub_eq_zero.1 h]
    exact hXY
  · refine ⟨-1, fun x y hc0 => ?_⟩
    obtain ⟨rfl, rfl⟩ := hcoord x y hc0
    rw [Units.val_neg, Units.val_one, neg_one_mul, neg_zsmul, natCast_zsmul, ← hudef]
    rw [← hXc, show y ^ l ^ 2 = -Y by linear_combination h]
    exact coords_neg hXY

end E4G
end PadicSections.G.LocalCurveModels
