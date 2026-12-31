import Gln.ForMathlib.NumberField.Approximation.Scale
import Gln.GaussianModel.AbcAndZeta.Vojta.Abc.Centre
import Gln.GaussianModel.AbcAndZeta.Vojta.Abc.OrderApproximation
import Gln.GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.Main
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Function Real NumberField WittJet WittVanishing OrderWithModulus

noncomputable section

namespace Abc

theorem poleOrder_mul_le {D M : ℕ} {k : ℤ} {l y ρ η : ℝ} (hM : D ≤ M) (nonneg : 0 ≤ y)
    (y_le : y ≤ ρ + 2 * η) (lower : 0 ≤ l - k * y) (upper : l - k * y ≤ 3 * η) :
    poleOrder D D M (fun _ : Unit ↦ k) * y ≤ D * (ρ - l) + (M - D) * l⁻ + 5 * M * η := by
  obtain ⟨G, G_le, min_eq⟩ : ∃ G : ℕ, D + G ≤ M ∧ min (D * k) (M * k) = (D + G) * k := by
    obtain eq | eq := min_choice (D * k) (M * k)
    · exact ⟨0, hM, by simp [eq]⟩
    · exact ⟨M - D, by omega, by simp [eq, hM]⟩
  replace G_le : (D + G : ℝ) ≤ M := mod_cast G_le
  calc _ ≤ D * (y - l) + G * -l + (D + G) * (l - k * y) := by
        grw [poleOrder_le, Fintype.sum_unique, min_eq]
        exact le_of_eq (by push_cast; ring)
    _ ≤ D * (ρ + 2 * η - l) + (M - D) * l⁻ + M * (3 * η) := by
        grw [neg_le_negPart l, G_le, show (G : ℝ) ≤ M - D by linarith, upper, y_le]
    _ ≤ _ := by nlinarith [G.cast_nonneg (α := ℝ)]

variable {F : Type} [Field F] [NumberField F] {r D M : ℕ} {x : F}

structure Chart (r e : ℕ) where
  c : Fin 2
  k : Set.Icc (-r : ℤ) r
  i : Fin e
  (scaled shifted : Bool)

instance {r e : ℕ} : Finite (Chart r e) := .of_equiv _ (proxy_equiv% (Chart r e))

namespace Chart

variable {e : ℕ} (f : Chart r e)

section Ring

variable {A : Type} [CommRing A] (x y : A)

def scale (u : Aˣ) : Aˣ := bif f.scaled then u else 1

def shift : A := bif f.shifted then y else 0

def coordinate (u : Aˣ) : A := (x - (f.c : ℕ)) * (f.scale u ^ (-f.k.val)).val

def localInteger (U w : A) : Fin 4 → A :=
  ![f.shift y, U ^ (f.i.val + 1), U ^ f.i.val * (w - f.shift y), (w - f.shift y) ^ (f.i.val + 1)]

end Ring

def poleExponent (D M : ℕ) : ℤ := poleOrder D D M (fun _ : Unit ↦ f.k) + D * f.i.val

abbrev order (u : Fˣ) (v : Place F) : ℝ := -log (v.abs (f.scale u).val)

def IsValidAt (R : OrderWithModulus F) (x y : F) (u : Fˣ) (v : Place F) : Prop :=
  ∀ l, R.IsNear 0 (f.localInteger y (f.scale u).val (f.coordinate x u) l) v

variable {R : OrderWithModulus F} {u : Fˣ}

theorem hasFiniteSupport_order (f : Place F → Chart r e) (u : Fˣ) :
    HasFiniteSupport fun v ↦ (f v).order u v :=
  (hasFiniteSupport_log_abs_apply (fun s ↦ (bif s then u else 1).val) fun v ↦ (f v).scaled).neg

theorem abs_coordinate_le {v : Place F} (hc : f.c = nearerCentre x v) :
    v.abs (f.coordinate x u) ≤ exp (f.k.val * f.order u v - orderAtCentre x v) := by
  grw [coordinate, map_mul, hc, abs_sub_nearerCentre_le, sub_eq_neg_add, exp_add]
  simp [← log_zpow, exp_neg, exp_log, zpow_pos]

theorem poleOrder_mul_le_radical (v : Place F) (hM : D ≤ M) {k : ℤ} {y : ℝ}
    (y_mem : y ∈ v.valueGroup) (y_pos : 0 < y) (lower : 0 ≤ orderAtCentre x v - k * y)
    (upper : orderAtCentre x v - k * y ≤ 3 * (y - v.valueGroupStep)) :
    poleOrder D D M (fun _ : Unit ↦ k) * y ≤
      D * ((radicalPlaces x).indicator Place.valueGroupStep v - orderAtCentre x v) +
        (M - D) * log⁺ (v.abs x) + 5 * M * (y - v.valueGroupStep) := by
  set ℓ := orderAtCentre x v
  set σ := v.valueGroupStep
  set rad := (radicalPlaces x).indicator Place.valueGroupStep v
  have rad_nonneg : 0 ≤ rad := Set.indicator_apply_nonneg fun _ ↦ v.valueGroupStep_nonneg
  have degree_nonneg : (0 : ℝ) ≤ M - D := sub_nonneg.2 (mod_cast hM)
  have height_nonneg : 0 ≤ log⁺ (v.abs x) := posLog_nonneg
  obtain le | lt := le_or_gt y (rad + 2 * (y - σ))
  ·
    have ℓ_le : ℓ⁻ ≤ log⁺ (v.abs x) := sup_le (neg_orderAtCentre_le x v) height_nonneg
    grw [poleOrder_mul_le hM y_pos.le le lower upper, ℓ_le]
  have σ_le : σ ≤ y := v.valueGroupStep_le y_mem y_pos
  have deep : σ < y → σ ≤ y - σ := v.le_sub_valueGroupStep v.valueGroupStep_mem y_mem
  have y_eq : y = σ := σ_le.antisymm' (not_lt.1 fun σ_lt ↦ by linarith [deep σ_lt])
  have ℓ_eq : ℓ = 0 := orderAtCentre_eq_zero fun hv ↦ by
    linarith [show rad = σ from Set.indicator_of_mem hv _]
  have k_eq : k = 0 := by simpa [y_pos.ne'] using show k * y = 0 by linarith
  have nonneg : 0 ≤ D * rad + (M - D) * log⁺ (v.abs x) := by positivity
  simpa [poleOrder, k_eq, ℓ_eq, y_eq, funext_iff] using nonneg

theorem exists_poleExponent_mul_order_le (v : Place F) {d q : ℝ} (hr : 0 < r) (he : 0 < e)
    (hM : D ≤ M) (d_mem : d ∈ v.valueGroup) (nonneg : 0 ≤ d)
    (add_le : |orderAtCentre x v| + d ≤ r * q) (le_mul : d ≤ e * q)
    (rounded : q ≠ 0 → -log (v.abs u) - q ∈ Set.Ioc 0 (v.valueGroupStep + v.arch * 4)) :
    ∃ f : Chart r e, d ≤ (f.i.val + 1) * f.order u v ∧ v.abs (f.coordinate x u) ≤ 1 ∧
      (v.valueGroupStep < f.order u v → v.abs (f.coordinate x u) ≤ exp (-min (f.order u v) d)) ∧
      f.poleExponent D M * f.order u v ≤
        D * ((radicalPlaces x).indicator Place.valueGroupStep v + (d - v.valueGroupStep)⁺ -
          orderAtCentre x v) + (M - D) * log⁺ (v.abs x) + 5 * M * (q + v.arch * 4) := by
  set ℓ := orderAtCentre x v
  set σ := v.valueGroupStep
  set rad := (radicalPlaces x).indicator Place.valueGroupStep v
  obtain rfl | ne := eq_or_ne q 0
  ·
    have ℓ_eq : ℓ = 0 := abs_nonpos_iff.1 (by linarith)
    obtain rfl : d = 0 := by linarith [abs_nonneg ℓ]
    let f : Chart r e := ⟨nearerCentre x v, ⟨0, by simp⟩, ⟨0, he⟩, false, false⟩
    have order_eq : f.order u v = 0 := by simp [order, scale, f]
    have integral : v.abs (f.coordinate x u) ≤ 1 := by
      simpa [f, show orderAtCentre x v = 0 from ℓ_eq] using f.abs_coordinate_le (u := u) rfl
    refine ⟨f, by rw [order_eq, mul_zero], integral,
      fun _ ↦ by rwa [order_eq, min_self, neg_zero, exp_zero], ?_⟩
    have rad_nonneg : 0 ≤ rad := Set.indicator_apply_nonneg fun _ ↦ v.valueGroupStep_nonneg
    have degree_nonneg : (0 : ℝ) ≤ M - D := sub_nonneg.2 (mod_cast hM)
    rw [order_eq, mul_zero, ℓ_eq, sub_zero]
    positivity [posLog_nonneg (x := v.abs x)]
  set y := -log (v.abs u)
  have q_lt : q < y := sub_pos.1 (rounded ne).1
  have error_le : y - σ ≤ q + v.arch * 4 := by linarith [(rounded ne).2]
  have d_lt : d < e * y := by grw [le_mul]; gcongr
  have y_pos : 0 < y := pos_of_mul_pos_right (nonneg.trans_lt d_lt) e.cast_nonneg
  have y_mem : y ∈ v.valueGroup := by simp [y]
  have σ_le : σ ≤ y := v.valueGroupStep_le y_mem y_pos
  set μ := min (2 * (y - σ)) d
  have μ_nonneg : 0 ≤ μ := le_min (by linarith) nonneg
  obtain ⟨k, lower, upper⟩ :
      ∃ k : Set.Icc (-r : ℤ) r, μ ≤ ℓ - k.val * y ∧ ℓ - k.val * y ≤ 3 * (y - σ) := by
    have μ_mem : μ ∈ v.valueGroup := min_rec' (· ∈ v.valueGroup)
      (v.natCast_mul_mem (sub_mem y_mem v.valueGroupStep_mem) 2) d_mem
    have abs_lt : |ℓ - μ| < r * y :=
      calc _ ≤ |ℓ| + d := by grw [abs_sub, abs_of_nonneg μ_nonneg, show μ ≤ d from min_le_right ..]
        _ ≤ r * q := add_le
        _ < r * y := by gcongr
    obtain ⟨k, -, (lower : 0 ≤ ℓ - μ - k.val * y), (upper : ℓ - μ - k.val * y ≤ y - σ)⟩ :=
      v.exists_sub_mul_mem_Icc (sub_mem (by simp [ℓ, orderAtCentre]) μ_mem) y_mem abs_lt
    exact ⟨k, by linarith, by linarith [show μ ≤ 2 * (y - σ) from min_le_left ..]⟩
  obtain ⟨i, i_le, power_le⟩ : ∃ i : Fin e, i.val * y ≤ (d - σ)⁺ ∧ d ≤ (i.val + 1) * y := by
    have sub_lt : (d - σ)⁺ < e * y :=
      d_lt.trans_le' (sup_le (sub_le_self _ v.valueGroupStep_nonneg) nonneg)
    obtain ⟨⟨i, _⟩, i_nonneg, i_le, le_i⟩ := v.exists_sub_mul_mem_Icc (l := (d - σ)⁺)
      (max_rec' (· ∈ v.valueGroup) (sub_mem d_mem v.valueGroupStep_mem) (zero_mem _)) y_mem
      ((abs_of_nonneg (posPart_nonneg _)).trans_lt sub_lt)
    lift i to ℕ using i_nonneg (posPart_nonneg _)
    push_cast at i_le le_i
    have i_lt : (i : ℝ) < e := lt_of_mul_lt_mul_right (by linarith) y_pos.le
    exact ⟨⟨i, mod_cast i_lt⟩, sub_nonneg.1 i_le, by linarith [le_posPart (d - σ)]⟩
  let f : Chart r e := ⟨nearerCentre x v, k, i, true, false⟩
  have order_eq : f.order u v = y := rfl
  have abs_le : v.abs (f.coordinate x u) ≤ exp (-μ) :=
    (f.abs_coordinate_le rfl).trans (exp_le_exp.2 (by rw [order_eq]; linarith))
  have integral : v.abs (f.coordinate x u) ≤ 1 := abs_le.trans (by simpa)
  have deep (lt : σ < y) : v.abs (f.coordinate x u) ≤ exp (-min y d) := by
    have le_sub : σ ≤ y - σ := v.le_sub_valueGroupStep v.valueGroupStep_mem y_mem lt
    grw [abs_le, show min y d ≤ μ from min_le_min_right _ (by linarith)]
  refine ⟨f, power_le, integral, deep, ?_⟩
  calc f.poleExponent D M * y = poleOrder D D M (fun _ : Unit ↦ k) * y + D * (i.val * y) := by
        push_cast [poleExponent, f]
        ring
    _ ≤ D * (rad - ℓ) + (M - D) * log⁺ (v.abs x) + 5 * M * (y - σ) + D * (d - σ)⁺ := by
        grw [poleOrder_mul_le_radical v hM y_mem y_pos (μ_nonneg.trans lower) upper, i_le]
    _ ≤ _ := by linear_combination 5 * M * error_le

theorem exists_forall_isValidAt [HasBasesInIntervals F] (f : Place F → Chart r e)
    (le : ∀ v, R.modulusSize v ≤ ((f v).i.val + 1) * (f v).order u v)
    (integral : ∀ v : Place F, v.abs ((f v).coordinate x u) ≤ 1)
    (deep : ∀ v : Place F, v.valueGroupStep < (f v).order u v →
      v.abs ((f v).coordinate x u) ≤ exp (-min ((f v).order u v) (R.modulusSize v))) :
    ∃ y, absLogHeight₁ y ≤ R.minkowskiThreshold ∧
      ∀ v, ∃ t, { f v with shifted := t }.IsValidAt R x y u v := by
  obtain ⟨y, height_le, near⟩ := R.exists_isNear_abs_sub_le fun v ↦ (f v).coordinate x u
  refine ⟨y, height_le, fun v ↦ ?_⟩
  specialize le v
  set κ := min ((f v).order u v) (R.modulusSize v)
  have κ_le : κ ≤ (f v).order u v := min_le_left ..
  have scale_le : v.abs ((f v).scale u).val ≤ exp (-κ) := by grw [κ_le, neg_neg, ← le_exp_log]
  obtain ⟨t, a_near, b_le⟩ : ∃ t, R.IsNear 0 (bif t then y else 0) v ∧
      v.abs ((f v).coordinate x u - bif t then y else 0) ≤ exp (-κ) := by
    by_cases small : v.abs ((f v).coordinate x u) ≤ exp (-κ)
    · exact ⟨false, .of_mem (zero_mem _) (by simp), by simpa⟩
    have ne : R.modulusSize v ≠ 0 := fun zero ↦ small ((integral v).trans (by simp [κ, zero]))
    obtain ⟨y_near, sub_le⟩ := near v ne (integral v)
    exact ⟨true, y_near, sub_le.trans (by grw [κ_le, not_lt.1 (mt (deep v) small)])⟩
  have le_mul : R.modulusSize v ≤ ((f v).i.val + 1) * κ := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min le (le_mul_of_one_le_left (R.modulusSize_nonneg v) (by simp))
  have form {a b : F} (ha : v.abs a ≤ exp (-κ)) (hb : v.abs b ≤ exp (-κ)) :
      R.IsNear 0 (a ^ (f v).i.val * b) v := .of_abs_le <| by
    grw [map_mul, map_pow, ha, hb, ← pow_succ, ← exp_nat_mul, le_mul]
    simp
  refine ⟨t, ?_⟩
  simp only [IsValidAt, localInteger, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, pow_succ]
  exact ⟨a_near, form scale_le scale_le, form scale_le b_le, form b_le b_le, nofun⟩

theorem exists_isValidAt_placeAverage_le [HasBasesInIntervals F] (he : 0 < e) (e_le : e ≤ r)
    (hM : D ≤ M) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) {δ : Place F → ℝ} (finite : HasFiniteSupport δ)
    (le_δ : ∀ v, (R.modulusSize v - v.valueGroupStep)⁺ ≤ δ v) {ε : ℝ}
    (hε : absLogHeight₁ x / r + R.minkowskiThreshold / e + 2 ≤ ε) :
    ∃ (y : F) (u : Fˣ) (f : Place F → Chart r e),
      (∀ l, absLogHeight₁ (![x, y, u] l) ≤ 28 * (r * e) * ε) ∧ (∀ v, (f v).IsValidAt R x y u v) ∧
      placeAverage (fun v ↦ (f v).poleExponent D M * (f v).order u v) ≤
        D * (logRadical x + placeAverage δ) - (2 * D - M) * absLogHeight₁ x + 15 * M * ε := by
  set h := absLogHeight₁ x
  set φ := R.minkowskiThreshold
  set ℓ := orderAtCentre x
  set d := R.modulusSize
  have hr : 0 < r := he.trans_le e_le
  have d_nonneg (v) : 0 ≤ d v := R.modulusSize_nonneg v
  have h_nonneg : 0 ≤ h / r := by positivity [absLogHeight₁_nonneg x]
  have φ_nonneg : 0 ≤ φ / e := by positivity [zero_le_one.trans R.one_le_minkowskiThreshold]
  let q (v) := (r : ℝ)⁻¹ * |ℓ v| + (e : ℝ)⁻¹ * d v
  have mean_le : placeAverage q + 5 ≤ 3 * ε := by
    have d_le : placeAverage d ≤ φ :=
      le_add_of_nonneg_left (zero_le_one.trans (one_le_logDegreeRootDiscr F))
    grw [placeAverage_add, placeAverage_const_mul, placeAverage_const_mul,
      placeAverage_abs_orderAtCentre_le, d_le, ← hε]
    linear_combination Nat.cast_inv_le_one (α := ℝ) r + 2 * φ_nonneg
  have sum_le : h + φ ≤ r * e * ε :=
    calc h + φ = r * 1 * (h / r) + 1 * e * (φ / e) := by field
      _ ≤ r * e * (h / r) + r * e * (φ / e) := by gcongr <;> exact Nat.one_le_cast.2 ‹_›
      _ ≤ r * e * ε := by grw [← hε, ← le_add_of_nonneg_right zero_le_two, mul_add]
  obtain ⟨u, height_u, rounded⟩ : ∃ u : Fˣ, absLogHeight₁ u.val ≤ 28 * (r * e) * ε ∧
      ∀ v, q v ≠ 0 → -log (v.abs u) - q v ∈ Set.Ioc 0 (v.valueGroupStep + v.arch * 4) := by
    have mem (v) : (r * e : ℕ) * q v ∈ v.valueGroup := by
      rw [show (r * e : ℕ) * q v = e * |ℓ v| + r * d v by push_cast [q]; field]
      exact add_mem (v.natCast_mul_mem (by simp [ℓ, orderAtCentre]) e)
        (v.natCast_mul_mem (R.modulusSize_mem v) r)
    obtain ⟨u, height_u, rounded⟩ := exists_neg_log_abs_sub_div_mem_Ioc (by fun_prop)
      (fun v ↦ by positivity [d_nonneg v]) mem (mul_pos hr he)
    refine ⟨u, ?_, fun v ↦ by simpa [hr.ne', he.ne'] using rounded v⟩
    calc _ ≤ 6 * (r * e * placeAverage q) + 10 * φ := by
          grw [height_u, placeAverage_const_mul, R.logDegreeRootDiscr_le_minkowskiThreshold,
            Nat.cast_mul]
      _ ≤ 6 * (r * e * (3 * ε)) + 10 * (r * e * ε) := by
          gcongr <;> linarith [absLogHeight₁_nonneg x]
      _ = _ := by ring
  have add_le (v) : |ℓ v| + d v ≤ r * q v := by
    have d_nonneg := d_nonneg v
    rw [← inv_mul_le_iff₀ (by positivity), mul_add]
    unfold q
    gcongr
  have le_mul (v) : d v ≤ e * q v :=
    (inv_mul_le_iff₀ (by positivity)).1 (le_add_of_nonneg_left (by positivity))
  choose f le_i integral deep pole_le using fun v ↦ exists_poleExponent_mul_order_le v hr he hM
    (R.modulusSize_mem v) (d_nonneg v) (add_le v) (le_mul v) (rounded v)
  obtain ⟨y, (height_y : absLogHeight₁ y ≤ φ), valid⟩ :=
    exists_forall_isValidAt f le_i integral deep
  choose t valid using valid
  have heights (l) : absLogHeight₁ (![x, y, u] l) ≤ 28 * (r * e) * ε := by
    have le : h + φ ≤ 28 * (r * e) * ε := by
      linarith [absLogHeight₁_nonneg x, R.one_le_minkowskiThreshold]
    fin_cases l
    · exact show h ≤ _ by linarith [R.one_le_minkowskiThreshold]
    · exact height_y.trans (by linarith [absLogHeight₁_nonneg x])
    · exact height_u
  refine ⟨y, u, fun v ↦ { f v with shifted := t v }, heights, valid, ?_⟩
  have finite_o := hasFiniteSupport_order f u
  have finite_rad := hasFiniteSupport_indicator_valueGroupStep (finite_radicalPlaces hx₀ hx₁)
  let rad := (radicalPlaces x).indicator Place.valueGroupStep
  calc placeAverage (fun v ↦ (f v).poleExponent D M * (f v).order u v)
      ≤ placeAverage fun v ↦
          D * (rad v + δ v - ℓ v) + (M - D) * log⁺ (v.abs x) + 5 * M * (q v + v.arch * 4) :=
        placeAverage_mono fun v ↦ by grw [pole_le, le_δ]
    _ = D * (placeAverage rad + placeAverage δ - placeAverage ℓ) +
          (M - D) * placeAverage (fun v : Place F ↦ log⁺ (v.abs x)) +
          5 * M * (placeAverage q + 4) := by
        rw [placeAverage_add, placeAverage_add, placeAverage_const_mul, placeAverage_const_mul,
          placeAverage_const_mul, placeAverage_sub, placeAverage_add, placeAverage_add,
          placeAverage_arch_mul]
    _ ≤ D * (logRadical x + placeAverage δ - (h - 1)) + (M - D) * h + 5 * M * (3 * ε - 1) := by
        grw [placeAverage_indicator_radicalPlaces, ← absLogHeight₁_eq_placeAverage,
          ← le_placeAverage_orderAtCentre, show placeAverage q + 4 ≤ 3 * ε - 1 by linarith]
    _ ≤ _ := by linarith [show (D : ℝ) ≤ 5 * M by norm_cast; omega]

end Chart

end Abc
