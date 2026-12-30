import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces.SimplePole

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem extendsRatFuncDeriv_dx₂ : ExtendsRatFuncDeriv (dx k F) := by
  have h : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := F)).exists
  unfold dx
  rw [dif_pos h]
  exact h.choose_spec

theorem dx_algebraMap_eq_ratDeriv (g : RatFunc k) : dx k F (algebraMap (RatFunc k) F g) = algebraMap (RatFunc k) F (ratDeriv g) :=
  extendsRatFuncDeriv_dx₂ g

theorem dx_algebraMap_polynomial_eq_derivative (P : k[X]) : dx k F (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) P)) =
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (derivative P)) := by
  rw [dx_algebraMap_eq_ratDeriv, ratDeriv_algebraMap_thm]

theorem dx_X_sub_C_eq_one (α : k) : dx k F (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X - C α))) = 1 := by
  rw [dx_algebraMap_polynomial_eq_derivative, derivative_X_sub_C, map_one, map_one]

theorem dx_X_eq_one : dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
  rw [← RatFunc.algebraMap_X, dx_algebraMap_polynomial_eq_derivative, derivative_X, map_one, map_one]

theorem formOrder_one_eq_ord_sub_one (V : Place k F) {y : F} (hy : ord V y ≠ 0) (hdy : dx k F y = 1) : formOrder₂ V 1 = ord V y - 1 := by
  have := (ordw_dx_eq_ord_sub_one V hy).2
  rwa [hdy] at this

theorem le_ordw_add_or_add_eq_zero (V : Place k F) {a b : F} {n : ℤ} (ha : a = 0 ∨ n ≤ formOrder₂ V a) (hb : b = 0 ∨ n ≤ formOrder₂ V b) :
    a + b = 0 ∨ n ≤ formOrder₂ V (a + b) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have hdt := dx_ne_zero_of_uniformiser V ht
  simp only [ordw_eq_ord_div_dx_uniformizer V ht] at ha hb ⊢
  have ha' : a / dx k F t = 0 ∨ n ≤ ord V (a / dx k F t) := ha.imp (fun h => by rw [h, zero_div]) id
  have hb' : b / dx k F t = 0 ∨ n ≤ ord V (b / dx k F t) := hb.imp (fun h => by rw [h, zero_div]) id
  rcases ord_add_ge V ha' hb' with h | h
  · left
    rw [← add_div] at h
    exact (div_eq_zero_iff.mp h).resolve_right hdt
  · right
    rwa [← add_div] at h

theorem logDeriv_eq_ord_mul_add_logDeriv_unit (V : Place k F) {f : F} (hf : f ≠ 0) {t : F} (ht : IsUnif V t) :
    ∃ u : F, u ≠ 0 ∧ ord V u = 0 ∧ dx k F f / f = (ord V f : F) * (dx k F t / t) + dx k F u / u := by
  set n := ord V f
  set u := f / t ^ n with hu
  have htn : t ^ n ≠ 0 := zpow_ne_zero n ht.1
  have hu0 : u ≠ 0 := div_ne_zero hf htn
  have hou : ord V u = 0 := by
    rw [hu, ord_div V hf htn, ord_zpow, ord_unif V ht]; omega
  have hfu : f = t ^ n * u := by rw [hu]; field_simp
  have hlog := dlog_logDeriv (dx k F) ht.1 hu0 n
  rw [← hfu] at hlog
  exact ⟨u, hu0, hou, hlog⟩

theorem dlog_eq_zero_or_neg_one_le_formOrder (V : Place k F) {f : F} (hf : f ≠ 0) : dx k F f / f = 0 ∨ -1 ≤ formOrder₂ V (dx k F f / f) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨u, hu0, hou, hlog⟩ := logDeriv_eq_ord_mul_add_logDeriv_unit V hf ht
  rw [hlog]
  apply le_ordw_add_or_add_eq_zero V
  · by_cases hn0 : (ord V f : F) = 0
    · left; rw [hn0, zero_mul]
    right
    have hdt := dx_ne_zero_of_uniformiser V ht
    rw [ordw_mul_eq_ord_add_ordw V hn0 (div_ne_zero hdt ht.1)]
    have e1 : dx k F t / t = t⁻¹ * dx k F t := by rw [div_eq_mul_inv, mul_comm]
    have hot : ord V t ≠ 0 := by rw [ord_unif V ht]; omega
    rw [e1, ordw_mul_eq_ord_add_ordw V (inv_ne_zero ht.1) hdt, ord_inv, (ordw_dx_eq_ord_sub_one V hot).2, ord_unif V ht]
    have : ord V (ord V f : F) = 0 := by
      rw [show (ord V f : F) = algebraMap k F (ord V f : k) by simp, ord_const]
    omega
  · by_cases hdu : dx k F u = 0
    · left; rw [hdu, zero_div]
    right
    have e1 : dx k F u / u = u⁻¹ * dx k F u := by rw [div_eq_mul_inv, mul_comm]
    rw [e1, ordw_mul_eq_ord_add_ordw V (inv_ne_zero hu0) hdu, ord_inv, hou]
    have := ordw_dx_nonneg_of_mem V ((mem_iff_ord V u).mpr hou.ge)
    omega

theorem mul_logDeriv_mem_place (V : Place k F) {l f : F} (hl : ord V l ≠ 0) (hdl : dx k F l = 1) (hf : f ≠ 0) :
    l * (dx k F f / f) ∈ V.1 := by
  by_cases hy : l * (dx k F f / f) = 0
  · rw [hy]; exact zero_mem _
  have hl0 : l ≠ 0 := fun h => hl (by rw [h, ord_zero])
  have hd0 : dx k F f / f ≠ 0 := right_ne_zero_of_mul hy
  rw [mem_iff_ord]
  have h1 := ordw_eq_ord_add_ordw_one V hy
  have h2 := ordw_mul_eq_ord_add_ordw V hl0 hd0
  have h3 := formOrder_one_eq_ord_sub_one V hl hdl
  have h4 := (dlog_eq_zero_or_neg_one_le_formOrder V hf).resolve_left hd0
  omega

theorem res_mul_logDeriv_eq_ord_mul (Q : Place k F) {e f : F} (hf : f ≠ 0) {c : k} (hc : Q.1.valuation (e - algebraMap k F c) < 1) :
    placeResidue Q (e * dx k F f / f) = (ord Q f : k) * c := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm Q
  obtain ⟨u, hu0, hou, hlog⟩ := logDeriv_eq_ord_mul_add_logDeriv_unit Q hf ht
  have he : e ∈ Q.1 := by
    have h1 : e - algebraMap k F c ∈ Q.1 := (Q.1.valuation_le_one_iff _).mp hc.le
    have := add_mem h1 (Q.2.1 c)
    rwa [sub_add_cancel] at this
  have split : e * dx k F f / f = ((ord Q f : F) * e) * dx k F t / t + e * (dx k F u / u) := by
    rw [mul_div_assoc, hlog]; ring
  rw [split, resF_add_eq]
  have r1 : placeResidue Q (((ord Q f : F) * e) * dx k F t / t) = (ord Q f : k) * c := by
    apply resF_mul_dlog_uniformiser Q ht
    have e2 : (ord Q f : F) * e - algebraMap k F ((ord Q f : k) * c) =
        algebraMap k F (ord Q f : k) * (e - algebraMap k F c) := by
      rw [map_mul, map_intCast]; ring
    rw [e2, map_mul]
    calc _ ≤ 1 * Q.1.valuation (e - algebraMap k F c) :=
          mul_le_mul_left ((Q.1.valuation_le_one_iff _).mpr (Q.2.1 _)) _
      _ < 1 := by rw [one_mul]; exact hc
  have r2 : placeResidue Q (e * (dx k F u / u)) = 0 := by
    apply dlog_resF_eq_zero_of_isRegularAt Q
    rw [regular_iff]
    by_cases h0 : e * (dx k F u / u) = 0
    · rw [h0, ordw_zero_eq_zero]
    have he0 : e ≠ 0 := left_ne_zero_of_mul h0
    have hdu0 : dx k F u / u ≠ 0 := right_ne_zero_of_mul h0
    have hdu : dx k F u ≠ 0 := fun h => hdu0 (by rw [h, zero_div])
    rw [ordw_mul_eq_ord_add_ordw Q he0 hdu0, show dx k F u / u = u⁻¹ * dx k F u by rw [div_eq_mul_inv, mul_comm],
      ordw_mul_eq_ord_add_ordw Q (inv_ne_zero hu0) hdu, ord_inv, hou]
    have h5 := ordw_dx_nonneg_of_mem Q ((mem_iff_ord Q u).mpr hou.ge)
    have h6 := (mem_iff_ord Q e).mp he
    omega
  rw [r1, r2, add_zero]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
