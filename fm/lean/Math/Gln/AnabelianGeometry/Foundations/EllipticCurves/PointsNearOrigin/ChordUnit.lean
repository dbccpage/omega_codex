import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Monomial
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.QuotientByLinearFactor
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.BasePoint
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalFormUniqueness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem chordUnit_class_eq_discPoint {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O}
    (C : PolarGapLaurentChart D S K) (la : S) (h2n : ‖(2 : S)‖ = 1) (xs : ℤ → S) (x y : K)
    (hxs1 : ∀ i, ‖xs i‖ ≤ 1) (hxs2 : xs (-2) = 1) (hxs3 : ∀ i < -2, xs i = 0)
    (hco : ∀ i, C.co x 0 i = xs i ∧ C.co y 0 i = -xs (i + 1))
    (hEq : y ^ 2 = x * (x - 1) * (x - C.c la)) (x₀ y₀ x₁ y₁ : S) (hx0 : ‖x₀‖ ≤ 1) (hy0 : ‖y₀‖ = 1)
    (hx : ‖x₁ - x₀‖ < 1) (hy : ‖y₁ - y₀‖ < 1) (hne : x₁ ≠ x₀) :
    ∃ w xq yq : S, w ≠ 0 ∧ ‖w‖ < 1 ∧
      C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) = C.toCe.cl (C.pt 0 w) ∧
      yq ^ 2 = xq * (xq - 1) * (xq - la) ∧ xq = -w * yq ∧ 1 < ‖xq‖ ∧
      (xq - x₀) * (y₁ + y₀) = (x₁ - x₀) * (yq + y₀) := by
  have hL : L1 := L1_holds
  have hN : N1 := oneUnitNormalForm_holds
  have hU : BoundedSeriesUnitCriterion := boundedSeriesUnitCriterion_holds
  have hR : WeierstrassPreparationDegreeOne := weierstrassPreparationDegreeOne_holds
  have hS : IsUltrametricDist S := C.ul.1
  have hyy : ‖y₁ + y₀‖ = 1 := by
    have e : y₁ + y₀ = 2 * y₀ + (y₁ - y₀) := by ring
    have h2y : ‖2 * y₀‖ = 1 := by rw [norm_mul, h2n, hy0, one_mul]
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2y]; exact hy.ne'), h2y]
    exact max_eq_left hy.le
  obtain ⟨m, hmdef⟩ : ∃ m, m = (x₁ - x₀) / (y₁ + y₀) := ⟨_, rfl⟩
  have hy10 : y₁ + y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hyy; exact zero_ne_one hyy
  have hmy : m * (y₁ + y₀) = x₁ - x₀ := by rw [hmdef]; exact div_mul_cancel₀ _ hy10
  have hm : ‖m‖ < 1 := by rw [hmdef, norm_div, hyy, div_one]; exact hx
  have hm0 : m ≠ 0 := by rw [hmdef]; exact div_ne_zero (sub_ne_zero.2 hne) hy10
  obtain ⟨L, hLdef⟩ : ∃ L, L = C.toLr := ⟨_, rfl⟩
  have hK : IsUltrametricDist K := ((hL 0 S K L).1).1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = DiscCoordinate₃ L := ⟨_, rfl⟩
  have hcoX : ∀ i, L.co x 0 i = (xs i : S) := fun i => by rw [hLdef]; exact (hco i).1
  have hcoY : ∀ i, L.co y 0 i = -((xs (i + 1) : S)) := fun i => by rw [hLdef]; exact (hco i).2
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = τ * (τ * x) := ⟨_, rfl⟩
  obtain ⟨Y3, hY3⟩ : ∃ Y3, Y3 = τ * (τ * (τ * y)) := ⟨_, rfl⟩
  have hcoX2 : ∀ i, L.co X2 0 i = (xs (i - 2) : S) := fun i => by
    rw [hX2, hτ, coeff_discCoordinate_mul, coeff_discCoordinate_mul, hcoX, show i - 1 - 1 = i - 2 by ring]
  have hYX : Y3 = -X2 := by
    apply singleDisc_ext L
    intro i
    rw [hY3, hτ, coeff_discCoordinate_mul, coeff_discCoordinate_mul, coeff_discCoordinate_mul, hcoY, map_neg, Pi.neg_apply, Pi.neg_apply,
      hcoX2, show i - 1 - 1 - 1 + 1 = i - 2 by ring]
  have hz : ∀ i < -2, xs i = 0 := fun i hi => hxs3 i hi
  have hpX2 : HasNoPolarPart L X2 := fun n hn => by rw [hcoX2, hz _ (by omega)]
  have hnX2 : ‖X2‖ ≤ 1 := (L.nr _ 1 zero_le_one).2 fun j i => by rw [fin_zero_add_one_eq_zero₂ j, hcoX2]; exact hxs1 _
  have hX20 : L.co X2 0 0 = 1 := by rw [hcoX2]; simp [hxs2]
  have hpτ : HasNoPolarPart L τ := by rw [hτ, discCoordinate_eq_monomial]; exact hasNoPolarPart_monomial L 1 1
  have hnτ : ‖τ‖ ≤ 1 := by rw [hτ]; exact norm_discCoordinate_le_one L hL
  have hn1 : ‖(1 : K)‖ ≤ 1 := singleDisc_norm_one_le hL L
  have hcτ0 : L.co τ 0 0 = 0 := by rw [hτ, discCoordinate_eq_monomial, coeff_discMonomial₂]; simp
  have hcτ1 : L.co τ 0 1 = 1 := by rw [hτ, discCoordinate_eq_monomial, coeff_discMonomial₂]; simp
  have hcc : ∀ s : S, L.c s = C.c s := fun s => by rw [hLdef]
  have hpm : ∀ {u v : K}, HasNoPolarPart L u → HasNoPolarPart L v → HasNoPolarPart L (u * v) :=
    fun hu hv => hasNoPolarPart_mul L hL hu hv
  have hnm : ∀ {u v : K}, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u * v‖ ≤ 1 := fun {u v} hu hv =>
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg u, norm_nonneg v])
  have hna : ∀ {u v : K}, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u + v‖ ≤ 1 := fun {u v} hu hv =>
    (IsUltrametricDist.norm_add_le_max u v).trans (max_le hu hv)
  have hns : ∀ {u v : K}, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u - v‖ ≤ 1 := fun {u v} hu hv => by
    rw [sub_eq_add_neg]; exact hna hu (by rw [norm_neg]; exact hv)
  have hnc : ∀ s : S, ‖s‖ ≤ 1 → ‖L.c s‖ ≤ 1 := fun s hs => by rw [singleDisc_norm_const]; exact hs
  have hy0' : ‖y₀‖ ≤ 1 := hy0.le
  obtain ⟨U, hUdef⟩ : ∃ U, U = X2 - L.c x₀ * (τ * τ) := ⟨_, rfl⟩
  have hpττ : HasNoPolarPart L (τ * τ) := hpm hpτ hpτ
  have hpU : HasNoPolarPart L U := by rw [hUdef]; exact hasNoPolarPart_sub L hpX2 (hpm (hasNoPolarPart_const L x₀) hpττ)
  have hnU : ‖U‖ ≤ 1 := by rw [hUdef]; exact hns hnX2 (hnm (hnc _ hx0) (hnm hnτ hnτ))
  have hcττ0 : L.co (τ * τ) 0 0 = 0 := by rw [const_coeff_mul_of_hasNoPolarPart L hpτ hpτ, hcτ0, zero_mul]
  have hU0 : L.co U 0 0 = 1 := by
    rw [hUdef, map_sub, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_single_disc, hcττ0, hX20, mul_zero, sub_zero]
  obtain ⟨Ui, hpUi, hnUi, hUUi⟩ := hU S K L U hpU hnU (by rw [hU0, norm_one])
  have hUi0 : L.co Ui 0 0 = 1 := by
    have := const_coeff_mul_of_hasNoPolarPart L hpU hpUi
    rw [hUUi, hU0, one_mul, singleDisc_coeff_one, if_pos rfl] at this
    exact this.symm
  obtain ⟨V, hVdef⟩ : ∃ V, V = Y3 + L.c y₀ * (τ * (τ * τ)) := ⟨_, rfl⟩
  have hpV : HasNoPolarPart L V := by
    rw [hVdef, hYX]
    exact hasNoPolarPart_add L (fun n hn => by rw [map_neg, Pi.neg_apply, Pi.neg_apply, hpX2 n hn, neg_zero])
      (hpm (hasNoPolarPart_const L y₀) (hpm hpτ hpττ))
  have hnV : ‖V‖ ≤ 1 := by
    rw [hVdef, hYX]; exact hna (by rw [norm_neg]; exact hnX2) (hnm (hnc _ hy0') (hnm hnτ (hnm hnτ hnτ)))
  have hV0 : L.co V 0 0 = -1 := by
    rw [hVdef, hYX, map_add, Pi.add_apply, Pi.add_apply, map_neg, Pi.neg_apply, Pi.neg_apply, hX20, coeff_const_mul_single_disc,
      const_coeff_mul_of_hasNoPolarPart L hpτ hpττ, hcτ0, zero_mul, mul_zero, add_zero]
  obtain ⟨Wv, hWdef⟩ : ∃ Wv, Wv = V * Ui := ⟨_, rfl⟩
  have hpW : HasNoPolarPart L Wv := by rw [hWdef]; exact hpm hpV hpUi
  have hnW : ‖Wv‖ ≤ 1 := by rw [hWdef]; exact hnm hnV hnUi
  have hW0 : L.co Wv 0 0 = -1 := by rw [hWdef, const_coeff_mul_of_hasNoPolarPart L hpV hpUi, hV0, hUi0, mul_one]
  obtain ⟨fq, hfdef⟩ : ∃ fq, fq = τ - L.c m * Wv := ⟨_, rfl⟩
  have hpf : HasNoPolarPart L fq := by rw [hfdef]; exact hasNoPolarPart_sub L hpτ (hpm (hasNoPolarPart_const L m) hpW)
  have hnf : ‖fq‖ ≤ 1 := by rw [hfdef]; exact hns hnτ (hnm (hnc _ hm.le) hnW)
  have hf0 : L.co fq 0 0 = m := by
    rw [hfdef, map_sub, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_single_disc, hcτ0, hW0]; ring
  have hf1 : ‖L.co fq 0 1‖ = 1 := by
    rw [hfdef, map_sub, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_single_disc, hcτ1]
    have ht : ‖m * L.co Wv 0 1‖ < 1 := by
      rw [norm_mul]
      calc ‖m‖ * ‖L.co Wv 0 1‖ ≤ ‖m‖ * 1 :=
            mul_le_mul_of_nonneg_left ((singleDisc_norm_coeff_le L Wv 0 1).trans hnW) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hm
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact ht.ne'),
      norm_one, norm_neg]
    exact max_eq_left ht.le
  obtain ⟨w, g, hwm, hpg, hng, hfg⟩ := hR S K L fq hpf hnf (by rw [hf0]; exact hm) hf1
  rw [hf0] at hwm
  rw [← hτ] at hfg
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hwm hm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, map_zero, sub_zero] at hfg
    have := congrArg (fun u => L.co u 0 0) hfg
    rw [hf0, hτ, coeff_discCoordinate_mul, hpg (0 - 1) (by omega)] at this
    exact hm0 this
  obtain ⟨τi, hτi⟩ : ∃ τi, τi = SingleDiscMonomial L (-1) 1 := ⟨_, rfl⟩
  have hττi : τ * τi = 1 := by rw [hτ, hτi]; exact discCoordinate_mul_monomial_neg_one L
  have hD : (x - L.c x₀) * (τ * τ * Ui) = 1 := by
    rw [← hUUi, hUdef, hX2]; ring
  have hDu : IsUnit (x - L.c x₀) := IsUnit.of_mul_eq_one _ hD
  have hinv : Ring.inverse (x - L.c x₀) = τ * τ * Ui := by
    calc Ring.inverse (x - L.c x₀) = Ring.inverse (x - L.c x₀) * ((x - L.c x₀) * (τ * τ * Ui)) := by rw [hD, mul_one]
      _ = τ * τ * Ui := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hDu, one_mul]
  have hep : ChordUnit C x y x₀ y₀ x₁ y₁ = τi * fq := by
    have e1 : ChordUnit C x y x₀ y₀ x₁ y₁ = 1 - L.c m * (y + L.c y₀) * Ring.inverse (x - L.c x₀) := by
      simp only [ChordUnit, ← hcc, ← hmdef]
    rw [e1, hinv, hfdef, hWdef, hVdef, hY3]
    linear_combination -(1 - L.c m * (y + L.c y₀) * (τ * τ * Ui)) * hττi
  have hpt : L.pt 0 w = 1 - L.c w * τi := by rw [hτi]; exact pt_eq_one_sub_const_mul_monomial L w
  have hepg : ChordUnit C x y x₀ y₀ x₁ y₁ = L.pt 0 w * g := by
    rw [hep, hfg, hpt]
    linear_combination g * hττi
  have hg1 : ‖g - 1‖ < 1 := by
    have e : τ * (g - 1) = L.c w * g - L.c m * Wv := by rw [← sub_eq_zero]; rw [hfdef] at hfg; linear_combination -hfg
    have := norm_discCoordinate_mul L (g - 1)
    rw [← hτ, e] at this
    rw [← this]
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · calc ‖L.c w * g‖ ≤ ‖L.c w‖ * ‖g‖ := norm_mul_le _ _
        _ ≤ ‖w‖ * 1 := by rw [singleDisc_norm_const]; exact mul_le_mul_of_nonneg_left hng (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hw1
    · rw [norm_neg]
      calc ‖L.c m * Wv‖ ≤ ‖L.c m‖ * ‖Wv‖ := norm_mul_le _ _
        _ ≤ ‖m‖ * 1 := by rw [singleDisc_norm_const]; exact mul_le_mul_of_nonneg_left hnW (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hm
  have hpt1 : ‖L.pt 0 w - 1‖ < 1 := lt_of_le_of_lt (norm_pt_sub_one_le₂ L 0 w) hw1
  obtain ⟨hN1, hN2, -⟩ := hN K C.toCe
  have hptu : IsUnit (L.pt 0 w) := by
    obtain ⟨v, -, hv, -⟩ := hN1 _ hpt1
    exact IsUnit.of_mul_eq_one _ hv
  have hgu : IsUnit g := by
    obtain ⟨v, -, hv, -⟩ := hN1 _ hg1
    exact IsUnit.of_mul_eq_one _ hv
  have hgB : g ∈ C.B := by
    rw [(C.ft g).2.1]
    have := (hasNoPolarPart_iff_polar_eq_zero L).1 hpg
    rwa [hLdef] at this
  have hclg : C.toCe.cl g = 0 := by
    rw [← class_one_eq_zero C.toCe]
    exact ((hN2 g 1 hgu isUnit_one).2).2 ⟨1, one_mem _, g, hgB, by simp [U1], hg1, by ring⟩
  have hcl : C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) = C.toCe.cl (C.pt 0 w) := by
    rw [hepg, (hN2 _ _ hptu hgu).1, hclg, add_zero, hLdef]
  have hevτ : L.ev τ 0 w = w := by
    have := ev_singleDiscMonomial L 1 1 w
    simp only [Nat.cast_one, one_mul, pow_one] at this
    rw [hτ, discCoordinate_eq_monomial]; exact this
  have hevττ : L.ev (τ * τ) 0 w = w ^ 2 := by rw [ev_mul_of_hasNoPolarPart L hL hpτ hpτ hw1, hevτ]; ring
  have hevτττ : L.ev (τ * (τ * τ)) 0 w = w ^ 3 := by
    rw [ev_mul_of_hasNoPolarPart L hL hpτ hpττ hw1, hevτ, hevττ]; ring
  obtain ⟨e2, hyp393⟩ : ∃ e2, e2 = L.ev X2 0 w := ⟨_, rfl⟩
  have hevU : L.ev U 0 w = e2 - x₀ * w ^ 2 := by
    rw [hUdef, singleDisc_ev_sub L _ _ hw1, ev_mul_of_hasNoPolarPart L hL (hasNoPolarPart_const L x₀) hpττ hw1, ev_const_single_disc, hevττ, hyp393]
  have hevV : L.ev V 0 w = -e2 + y₀ * w ^ 3 := by
    rw [hVdef, singleDisc_ev_add L _ _ hw1, hYX, singleDisc_ev_neg, ev_mul_of_hasNoPolarPart L hL (hasNoPolarPart_const L y₀) (hpm hpτ hpττ) hw1,
      ev_const_single_disc, hevτττ, hyp393]
  have key2 : (e2 - x₀ * w ^ 2) * L.ev Ui 0 w = 1 := by
    rw [← hevU, ← ev_mul_of_hasNoPolarPart L hL hpU hpUi hw1, hUUi, ← map_one L.c, ev_const_single_disc]
  have hfw : L.ev fq 0 w = 0 := by
    rw [hfg, ev_mul_of_hasNoPolarPart L hL (hasNoPolarPart_sub L hpτ (hasNoPolarPart_const L w)) hpg hw1, singleDisc_ev_sub L _ _ hw1, hevτ,
      ev_const_single_disc, sub_self, zero_mul]
  have hfev : L.ev fq 0 w = w - m * ((-e2 + y₀ * w ^ 3) * L.ev Ui 0 w) := by
    rw [hfdef, singleDisc_ev_sub L _ _ hw1, ev_mul_of_hasNoPolarPart L hL (hasNoPolarPart_const L m) hpW hw1, ev_const_single_disc, hevτ, hWdef,
      ev_mul_of_hasNoPolarPart L hL hpV hpUi hw1, hevV]
  have key1 : w = m * ((-e2 + y₀ * w ^ 3) * L.ev Ui 0 w) := by rw [hfw] at hfev; linear_combination -hfev
  have hkey : w * (e2 - x₀ * w ^ 2) = m * (-e2 + y₀ * w ^ 3) := by
    linear_combination (e2 - x₀ * w ^ 2) * key1 + m * (-e2 + y₀ * w ^ 3) * key2
  have hd : ‖e2 - 1‖ ≤ ‖w‖ := by
    have := norm_ev_le_of_const_coeff_eq_zero L (x := X2 - L.c 1) (by rw [map_sub, Pi.sub_apply, Pi.sub_apply, hX20, L.cs]; simp)
      (hns hnX2 (hnc 1 (by simp))) hw1
    rwa [singleDisc_ev_sub L _ _ hw1, ev_const_single_disc, ← hyp393] at this
  have he2 : ‖e2‖ = 1 := by
    have e : e2 = 1 + (e2 - 1) := by ring
    have hlt : ‖e2 - 1‖ < 1 := lt_of_le_of_lt hd hw1
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne'), norm_one]
    exact max_eq_left hlt.le
  have hEq' : y ^ 2 = x * (x - 1) * (x - L.c la) := by rw [hcc]; exact hEq
  have hc : Y3 * Y3 = X2 * (X2 - τ * τ) * (X2 - L.c la * (τ * τ)) := by
    rw [hY3, hX2]; linear_combination τ ^ 6 * hEq'
  have hpA : HasNoPolarPart L (X2 - τ * τ) := hasNoPolarPart_sub L hpX2 hpττ
  have hpB : HasNoPolarPart L (X2 - L.c la * (τ * τ)) := hasNoPolarPart_sub L hpX2 (hpm (hasNoPolarPart_const L _) hpττ)
  have hpY3 : HasNoPolarPart L Y3 := by
    rw [hYX]; exact fun n hn => by rw [map_neg, Pi.neg_apply, Pi.neg_apply, hpX2 n hn, neg_zero]
  have hcev : e2 * e2 = e2 * (e2 - w ^ 2) * (e2 - la * w ^ 2) := by
    have := congrArg (fun u => L.ev u 0 w) hc
    rw [ev_mul_of_hasNoPolarPart L hL hpY3 hpY3 hw1, ev_mul_of_hasNoPolarPart L hL (hpm hpX2 hpA) hpB hw1,
      ev_mul_of_hasNoPolarPart L hL hpX2 hpA hw1, singleDisc_ev_sub L _ _ hw1, singleDisc_ev_sub L _ _ hw1,
      ev_mul_of_hasNoPolarPart L hL (hasNoPolarPart_const L _) hpττ hw1, ev_const_single_disc, hevττ, hYX, singleDisc_ev_neg, ← hyp393] at this
    linear_combination this
  have hw3 : w ^ 3 ≠ 0 := pow_ne_zero 3 hw0
  refine ⟨w, e2 / w ^ 2, -e2 / w ^ 3, hw0, hw1, hcl, ?_, ?_, ?_, ?_⟩
  · have h6 : (-e2 / w ^ 3) ^ 2 - e2 / w ^ 2 * (e2 / w ^ 2 - 1) * (e2 / w ^ 2 - la) =
        (e2 * e2 - e2 * (e2 - w ^ 2) * (e2 - la * w ^ 2)) / w ^ 6 := by
      field_simp
    exact sub_eq_zero.1 (by rw [h6, sub_eq_zero.2 hcev, zero_div])
  · field_simp
  · rw [norm_div, norm_pow, he2]
    exact one_lt_one_div (pow_pos (norm_pos_iff.2 hw0) 2) (pow_lt_one₀ (norm_nonneg _) hw1 two_ne_zero)
  · have i1 : w ^ 3 * (e2 / w ^ 2 - x₀) = w * (e2 - x₀ * w ^ 2) := by field_simp
    have i2 : w ^ 3 * (m * (-e2 / w ^ 3 + y₀)) = m * (-e2 + y₀ * w ^ 3) := by field_simp
    have hl : e2 / w ^ 2 - x₀ = m * (-e2 / w ^ 3 + y₀) := mul_left_cancel₀ hw3 (i1.trans (hkey.trans i2.symm))
    rw [hl, ← hmy]; ring

end PadicSections.G.LocalCurveModels
