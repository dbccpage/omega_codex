import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PullbackOfForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LogarithmicResiduesDlog

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}

omit [CharZero k] [IsAlgClosed k] in
theorem const_mem_place₂ (P : M.FunctionFieldPlace) (a : k) : M.κ a ∈ P.1 := P.2.1 a

theorem valuation_sub_ev_lt_one (P : M.FunctionFieldPlace) {f : M.F} (hf : f ∈ P.1) : P.1.valuation (f - M.κ (CoordinatisedFunctionField.ev P f)) < 1 := by
  unfold CoordinatisedFunctionField.ev
  rw [if_pos hf]
  exact Classical.epsilon_spec (exists_value_thm P hf)

omit [CharZero k] [IsAlgClosed k] in
theorem place_ev_of_not_mem (P : M.FunctionFieldPlace) {f : M.F} (hf : f ∉ P.1) : CoordinatisedFunctionField.ev P f = 0 := by
  unfold CoordinatisedFunctionField.ev
  rw [if_neg hf]

omit [CharZero k] [IsAlgClosed k] in
theorem mem_place_of_valuation_sub_const_lt_one (P : M.FunctionFieldPlace) {f : M.F} {a : k} (h : P.1.valuation (f - M.κ a) < 1) : f ∈ P.1 := by
  have h1 : f - M.κ a ∈ P.1 := (P.1.valuation_le_one_iff _).mp h.le
  simpa using P.1.add_mem _ _ h1 (const_mem_place₂ P a)

omit [IsAlgClosed k] in
theorem place_valuation_const₂ (P : M.FunctionFieldPlace) {a : k} (ha : a ≠ 0) : P.1.valuation (M.κ a) = 1 := places_val_const P ha

omit [IsAlgClosed k] in
theorem const_eq_of_valuation_sub_lt_one₅ (P : M.FunctionFieldPlace) {f : M.F} {a b : k} (h : P.1.valuation (f - M.κ a) < 1)
    (h' : P.1.valuation (f - M.κ b) < 1) : a = b := by
  by_contra hn
  have h1 := P.1.valuation.map_sub_lt h' h
  have : f - M.κ b - (f - M.κ a) = M.κ (a - b) := by rw [map_sub]; ring
  rw [this, place_valuation_const₂ P (sub_ne_zero.mpr hn)] at h1
  exact lt_irrefl _ h1

theorem ev_eq_of_valuation_sub_lt_one (P : M.FunctionFieldPlace) {f : M.F} {a : k} (h : P.1.valuation (f - M.κ a) < 1) : CoordinatisedFunctionField.ev P f = a :=
  const_eq_of_valuation_sub_lt_one₅ P (valuation_sub_ev_lt_one P (mem_place_of_valuation_sub_const_lt_one P h)) h

theorem valuation_sub_const_lt_one_iff_ev (P : M.FunctionFieldPlace) (f : M.F) (a : k) : P.1.valuation (f - M.κ a) < 1 ↔ f ∈ P.1 ∧ CoordinatisedFunctionField.ev P f = a :=
  ⟨fun h => ⟨mem_place_of_valuation_sub_const_lt_one P h, ev_eq_of_valuation_sub_lt_one P h⟩, fun h => h.2 ▸ valuation_sub_ev_lt_one P h.1⟩

theorem place_ev_const (P : M.FunctionFieldPlace) (a : k) : CoordinatisedFunctionField.ev P (M.κ a) = a := ev_eq_of_valuation_sub_lt_one P (by simp)
theorem place_ev_zero₂ (P : M.FunctionFieldPlace) : CoordinatisedFunctionField.ev P (0 : M.F) = 0 := ev_eq_of_valuation_sub_lt_one P (by simp)
theorem place_ev_one (P : M.FunctionFieldPlace) : CoordinatisedFunctionField.ev P (1 : M.F) = 1 := ev_eq_of_valuation_sub_lt_one P (by simp)

theorem place_ev_add₂ (P : M.FunctionFieldPlace) {f g : M.F} (hf : f ∈ P.1) (hg : g ∈ P.1) : CoordinatisedFunctionField.ev P (f + g) = CoordinatisedFunctionField.ev P f + CoordinatisedFunctionField.ev P g := by
  apply ev_eq_of_valuation_sub_lt_one
  have := P.1.valuation.map_add_lt (valuation_sub_ev_lt_one P hf) (valuation_sub_ev_lt_one P hg)
  convert this using 2
  rw [map_add]; ring

theorem place_ev_mul₂ (P : M.FunctionFieldPlace) {f g : M.F} (hf : f ∈ P.1) (hg : g ∈ P.1) : CoordinatisedFunctionField.ev P (f * g) = CoordinatisedFunctionField.ev P f * CoordinatisedFunctionField.ev P g := by
  apply ev_eq_of_valuation_sub_lt_one
  have h1 : P.1.valuation (f * (g - M.κ (CoordinatisedFunctionField.ev P g))) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((P.1.valuation_le_one_iff _).mpr hf) zero_le (valuation_sub_ev_lt_one P hg)
  have h2 : P.1.valuation (M.κ (CoordinatisedFunctionField.ev P g) * (f - M.κ (CoordinatisedFunctionField.ev P f))) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((P.1.valuation_le_one_iff _).mpr (const_mem_place₂ P _)) zero_le (valuation_sub_ev_lt_one P hf)
  convert P.1.valuation.map_add_lt h1 h2 using 2
  rw [map_mul]; ring

theorem place_ev_eq_zero_iff (P : M.FunctionFieldPlace) {f : M.F} (hf : f ∈ P.1) : CoordinatisedFunctionField.ev P f = 0 ↔ P.1.valuation f < 1 := by
  have := valuation_sub_const_lt_one_iff_ev P f 0
  simp only [map_zero, sub_zero] at this
  rw [this]; simp [hf]

theorem isResidueMap_place_ev (P : M.FunctionFieldPlace) : IsResidueMap₂ P.1 (CoordinatisedFunctionField.ev P) :=
  ⟨fun _ ha _ hb => place_ev_add₂ P ha hb, fun _ ha _ hb => place_ev_mul₂ P ha hb, fun _ ha => place_ev_eq_zero_iff P ha,
    fun y => ⟨M.κ y, const_mem_place₂ P y, place_ev_const P y⟩⟩

def placeEvalRingHom (P : M.FunctionFieldPlace) : P.1 →+* k where
  toFun f := CoordinatisedFunctionField.ev P f
  map_one' := place_ev_one P
  map_zero' := place_ev_zero₂ P
  map_mul' a b := place_ev_mul₂ P a.2 b.2
  map_add' a b := place_ev_add₂ P a.2 b.2

theorem place_ev_neg₂ (P : M.FunctionFieldPlace) (f : M.F) : CoordinatisedFunctionField.ev P (-f) = -CoordinatisedFunctionField.ev P f := by
  by_cases hf : f ∈ P.1
  · exact map_neg (placeEvalRingHom P) ⟨f, hf⟩
  · rw [place_ev_of_not_mem P hf, place_ev_of_not_mem P (fun h => hf (by simpa using P.1.neg_mem _ h)), neg_zero]

theorem place_ev_sub₂ (P : M.FunctionFieldPlace) {f g : M.F} (hf : f ∈ P.1) (hg : g ∈ P.1) : CoordinatisedFunctionField.ev P (f - g) = CoordinatisedFunctionField.ev P f - CoordinatisedFunctionField.ev P g :=
  map_sub (placeEvalRingHom P) ⟨f, hf⟩ ⟨g, hg⟩

theorem place_ev_pow₂ (P : M.FunctionFieldPlace) {f : M.F} (hf : f ∈ P.1) (n : ℕ) : CoordinatisedFunctionField.ev P (f ^ n) = CoordinatisedFunctionField.ev P f ^ n :=
  map_pow (placeEvalRingHom P) ⟨f, hf⟩ n

omit [CharZero k] [IsAlgClosed k] in
theorem smul_mem_place (P : M.FunctionFieldPlace) (a : k) {f : M.F} (hf : f ∈ P.1) : a • f ∈ P.1 := by
  rw [Algebra.smul_def]; exact P.1.mul_mem _ _ (const_mem_place₂ P a) hf

theorem place_ev_smul (P : M.FunctionFieldPlace) (a : k) {f : M.F} (hf : f ∈ P.1) : CoordinatisedFunctionField.ev P (a • f) = a * CoordinatisedFunctionField.ev P f := by
  rw [Algebra.smul_def, place_ev_mul₂ P (const_mem_place₂ P a) hf, place_ev_const]

theorem place_ev_sum₂ {ι : Type*} (P : M.FunctionFieldPlace) (s : Finset ι) {f : ι → M.F} (hf : ∀ i ∈ s, f i ∈ P.1) :
    CoordinatisedFunctionField.ev P (∑ i ∈ s, f i) = ∑ i ∈ s, CoordinatisedFunctionField.ev P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [place_ev_zero₂]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, place_ev_add₂ P (hf a (by simp)) (sum_mem fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

theorem place_ev_prod₂ {ι : Type*} (P : M.FunctionFieldPlace) (s : Finset ι) {f : ι → M.F} (hf : ∀ i ∈ s, f i ∈ P.1) :
    CoordinatisedFunctionField.ev P (∏ i ∈ s, f i) = ∏ i ∈ s, CoordinatisedFunctionField.ev P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [place_ev_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, place_ev_mul₂ P (hf a (by simp)) (prod_mem fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

theorem valuation_eq_one_of_ev_ne_zero (P : M.FunctionFieldPlace) {f : M.F} (h : CoordinatisedFunctionField.ev P f ≠ 0) : P.1.valuation f = 1 := by
  have hf : f ∈ P.1 := by_contra fun hn => h (place_ev_of_not_mem P hn)
  exact le_antisymm ((P.1.valuation_le_one_iff _).mpr hf) (not_lt.mp fun h' => h ((place_ev_eq_zero_iff P hf).mpr h'))

theorem inv_mem_place_of_ev_ne_zero (P : M.FunctionFieldPlace) {f : M.F} (h : CoordinatisedFunctionField.ev P f ≠ 0) : f⁻¹ ∈ P.1 := by
  rw [← P.1.valuation_le_one_iff, map_inv₀, valuation_eq_one_of_ev_ne_zero P h, inv_one]

theorem place_ev_inv (P : M.FunctionFieldPlace) {f : M.F} (h : CoordinatisedFunctionField.ev P f ≠ 0) : CoordinatisedFunctionField.ev P f⁻¹ = (CoordinatisedFunctionField.ev P f)⁻¹ := by
  have hf : f ∈ P.1 := by_contra fun hn => h (place_ev_of_not_mem P hn)
  have h0 : f ≠ 0 := by rintro rfl; exact h (place_ev_zero₂ P)
  apply eq_inv_of_mul_eq_one_right
  rw [← place_ev_mul₂ P hf (inv_mem_place_of_ev_ne_zero P h), mul_inv_cancel₀ h0, place_ev_one]

theorem place_ev_div (P : M.FunctionFieldPlace) {f g : M.F} (hf : f ∈ P.1) (h : CoordinatisedFunctionField.ev P g ≠ 0) : CoordinatisedFunctionField.ev P (f / g) = CoordinatisedFunctionField.ev P f / CoordinatisedFunctionField.ev P g := by
  rw [div_eq_mul_inv, place_ev_mul₂ P hf (inv_mem_place_of_ev_ne_zero P h), place_ev_inv P h, div_eq_mul_inv]

theorem mem_place_iff_ord_nonneg₂ (P : M.FunctionFieldPlace) (f : M.F) : f ∈ P.1 ↔ f = 0 ∨ 0 ≤ ord P f := by
  rw [mem_iff_ord]
  exact ⟨Or.inr, fun h => h.elim (fun h => by rw [h, ord_zero]) id⟩

theorem valuation_lt_one_iff_ord_pos₂ (P : M.FunctionFieldPlace) (f : M.F) : P.1.valuation f < 1 ↔ f = 0 ∨ 0 < ord P f := val_lt_one_iff P f

theorem place_ev_ne_zero_iff (P : M.FunctionFieldPlace) (f : M.F) : CoordinatisedFunctionField.ev P f ≠ 0 ↔ f ≠ 0 ∧ ord P f = 0 := by
  by_cases hf : f ∈ P.1
  · rw [Ne, place_ev_eq_zero_iff P hf, valuation_lt_one_iff_ord_pos₂]
    have := (mem_iff_ord P f).mp hf
    constructor
    · intro h; push Not at h; exact ⟨h.1, by omega⟩
    · rintro ⟨h1, h2⟩ (h | h)
      · exact h1 h
      · omega
  · rw [place_ev_of_not_mem P hf]
    rw [mem_iff_ord] at hf
    simp only [ne_eq, not_true, false_iff, not_and]
    omega

theorem infinite_places₂ : Infinite M.FunctionFieldPlace := infinite_places

omit [CharZero k] [IsAlgClosed k] in
theorem algebraMap_ratFunc_C_eq_const₂ (a : k) : algebraMap (RatFunc k) M.F (RatFunc.C a) = M.κ a := by
  rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem algebraMap_X_sub_C_eq_x_sub_const (a : k) : algebraMap (RatFunc k) M.F (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C a)) = M.x - M.κ a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_sub, algebraMap_ratFunc_C_eq_const₂]; rfl

omit [CharZero k] [IsAlgClosed k] in
theorem x_sub_const_ne_zero (a : k) : M.x - M.κ a ≠ 0 := by
  rw [← algebraMap_X_sub_C_eq_x_sub_const, map_ne_zero]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)

omit [CharZero k] [IsAlgClosed k] in
theorem coordinate_x_ne_zero : M.x ≠ 0 := by simpa using x_sub_const_ne_zero (M := M) 0

theorem dx_coordinate_eq_one : dx k M.F M.x = 1 := dx_algebraMap_ratFunc_X

omit [CharZero k] [IsAlgClosed k] in
theorem dx_const_eq_zero (a : k) : dx k M.F (M.κ a) = 0 := (dx k M.F).map_algebraMap a

omit [CharZero k] [IsAlgClosed k] in
theorem xp_eq_none_iff_x_not_mem (P : M.FunctionFieldPlace) : CoordinatisedFunctionField.xp P = none ↔ M.x ∉ P.1 := by
  unfold CoordinatisedFunctionField.xp; split_ifs with h <;> simp [h]

omit [CharZero k] [IsAlgClosed k] in
theorem xp_eq_some_iff_mem_and_ev_eq (P : M.FunctionFieldPlace) (a : k) : CoordinatisedFunctionField.xp P = some a ↔ M.x ∈ P.1 ∧ CoordinatisedFunctionField.ev P M.x = a := by
  unfold CoordinatisedFunctionField.xp; split_ifs with h <;> simp [h]

omit [CharZero k] [IsAlgClosed k] in
theorem xp_eq_none_iff_liesOverInfty (P : M.FunctionFieldPlace) : CoordinatisedFunctionField.xp P = none ↔ LiesOverInfty P := by
  rw [xp_eq_none_iff_x_not_mem, ← P.1.valuation_le_one_iff, not_le]; rfl

theorem xp_eq_some_iff_liesOver (P : M.FunctionFieldPlace) (a : k) : CoordinatisedFunctionField.xp P = some a ↔ LiesOver P (Polynomial.X - Polynomial.C a) := by
  rw [xp_eq_some_iff_mem_and_ev_eq, LiesOver, algebraMap_X_sub_C_eq_x_sub_const, valuation_sub_const_lt_one_iff_ev]

omit [CharZero k] [IsAlgClosed k] in
theorem e_some {P : M.FunctionFieldPlace} {a : k} (h : CoordinatisedFunctionField.xp P = some a) : CoordinatisedFunctionField.e P = ord P (M.x - M.κ a) := by
  obtain ⟨h1, h2⟩ := (xp_eq_some_iff_mem_and_ev_eq P a).mp h
  unfold CoordinatisedFunctionField.e; rw [if_pos h1, h2]

omit [CharZero k] [IsAlgClosed k] in
theorem e_none {P : M.FunctionFieldPlace} (h : CoordinatisedFunctionField.xp P = none) : CoordinatisedFunctionField.e P = -ord P M.x := by
  unfold CoordinatisedFunctionField.e; rw [if_neg ((xp_eq_none_iff_x_not_mem P).mp h)]

theorem one_le_ramificationIndex (P : M.FunctionFieldPlace) : 1 ≤ CoordinatisedFunctionField.e P := by
  unfold CoordinatisedFunctionField.e
  split_ifs with h
  · exact ((val_lt_one_iff P _).mp (valuation_sub_ev_lt_one P h)).resolve_left (x_sub_const_ne_zero _)
  · rw [mem_iff_ord] at h; omega

theorem ordw_one_of_xp_eq_some {P : M.FunctionFieldPlace} {a : k} (h : CoordinatisedFunctionField.xp P = some a) : formOrder₂ P (1 : M.F) = CoordinatisedFunctionField.e P - 1 := by
  have h1 := one_le_ramificationIndex P
  rw [e_some h] at h1 ⊢
  have := (ordw_dx_eq_ord_sub_one P (f := M.x - M.κ a) (by omega)).2
  rwa [map_sub, dx_coordinate_eq_one, dx_const_eq_zero, sub_zero] at this

theorem ordw_one_of_xp_eq_none {P : M.FunctionFieldPlace} (h : CoordinatisedFunctionField.xp P = none) : formOrder₂ P (1 : M.F) = -CoordinatisedFunctionField.e P - 1 := by
  have h1 := one_le_ramificationIndex P
  rw [e_none h] at h1 ⊢
  have := (ordw_dx_eq_ord_sub_one P (f := M.x) (by omega)).2
  rw [dx_coordinate_eq_one] at this
  omega

theorem finite_places_over_point (x : Option k) : {P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P = x}.Finite := by
  cases x with
  | none => simp only [xp_eq_none_iff_liesOverInfty]; exact finite_liesOverInfty_thm
  | some a => simp only [xp_eq_some_iff_liesOver]; exact finite_liesOver_thm (Polynomial.monic_X_sub_C a) (Polynomial.irreducible_X_sub_C a)

theorem res_regular (P : M.FunctionFieldPlace) {f : M.F} (h : 0 ≤ formOrder₂ P f) : placeResidue P f = 0 :=
  dlog_resF_eq_zero_of_isRegularAt P ((regular_iff P f).mpr h)

theorem res_mul_dlog_eq_ev_mul_ord (P : M.FunctionFieldPlace) {f g : M.F} (hf : f ∈ P.1) (hg : g ≠ 0) :
    placeResidue P (f * (dx k M.F g / g)) = CoordinatisedFunctionField.ev P f * (ord P g : k) := by
  have e1 : f * (dx k M.F g / g) = (f - M.κ (CoordinatisedFunctionField.ev P f)) * (dx k M.F g / g) + CoordinatisedFunctionField.ev P f • (dx k M.F g / g) := by
    rw [Algebra.smul_def]; ring
  rw [e1, resF_add_eq, resF_smul_eq, res_dlog_eq_ord P hg, res_regular, zero_add]
  rcases (val_lt_one_iff P _).mp (valuation_sub_ev_lt_one P hf) with h | h
  · rw [h, zero_mul, ordw_zero_eq_zero]
  by_cases hd : dx k M.F g = 0
  · rw [hd, zero_div, mul_zero, ordw_zero_eq_zero]
  have h0 : f - M.κ (CoordinatisedFunctionField.ev P f) ≠ 0 := by intro h0; rw [h0, ord_zero] at h; omega
  rw [ordw_mul_eq_ord_add_ordw P h0 (div_ne_zero hd hg), div_eq_inv_mul, ordw_mul_eq_ord_add_ordw P (inv_ne_zero hg) hd, ord_inv]
  by_cases ho : ord P g = 0
  · have := ordw_dx_nonneg_of_mem P ((mem_iff_ord P g).mpr ho.ge); omega
  · have := (ordw_dx_eq_ord_sub_one P ho).2; omega

end ProPGrothendieck.NodalCurveReduction
