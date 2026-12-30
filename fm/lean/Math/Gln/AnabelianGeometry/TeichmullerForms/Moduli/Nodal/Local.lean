import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero

variable {k E : Type} [Field k] [CommRing E] [Algebra k E] [IsFunctionRing k E]

theorem le_order_iff {a : LaurentSeries k} (ha : a ≠ 0) {m : ℤ} : m ≤ a.order ↔ ∀ l < m, a.coeff l = 0 :=
  HahnSeries.le_order_iff_forall ha

namespace Point
variable {P : Point k E} {f h x : E} {l m r : ℤ}

theorem mem_of_le (hf : f ∈ P.stalk l) (e : l ≤ m := by omega) : f ∈ P.stalk m := P.place.stalk_mono e hf

theorem mul_mem (hf : f ∈ P.stalk l) (hh : h ∈ P.stalk m) (e : l + m ≤ r := by omega) : f * h ∈ P.stalk r :=
  mem_of_le (l := l + m) (by rw [mem_stalk, map_mul, exp_add]; exact mul_le_mul' hf hh) e

@[simp] theorem one_mem : 1 ∈ P.stalk 0 := by simp [mem_stalk]

@[simp] theorem algebraMap_mem (a : k) : algebraMap k E a ∈ P.stalk 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ one_mem

theorem pow_mem (hf : f ∈ P.stalk l) (n : ℕ) : f ^ n ∈ P.stalk (n * l) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact mul_mem ih hf (by push_cast; linarith)

theorem aeval_mem (hf : f ∈ P.stalk 0) (p : Polynomial k) : Polynomial.aeval f p ∈ P.stalk 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (by simpa using pow_mem hf n)

theorem mem_stalk_zero : f ∈ P.stalk 0 ↔ P.component.restrict f ∈ P.place.ring := Place.mem_stalk_zero

theorem mem_of_restrict_eq_zero (hf : P.component.restrict f = 0) : f ∈ P.stalk m := by
  simp [mem_stalk, valuation_apply, hf]

variable (P f) in
theorem exists_mem_stalk : ∃ n : ℕ, f ∈ P.stalk n :=
  ⟨_, Place.mem_stalk_of_le (f := P.component.restrict f) (Int.self_le_toNat _)⟩

theorem mem_iff_le (hf : P.valuation f = exp l) : f ∈ P.stalk m ↔ l ≤ m := by rw [mem_stalk, hf, exp_le_exp]

theorem mem_of_valuation (hf : P.valuation f = exp l) : f ∈ P.stalk l := hf.le

theorem mul_mem_iff (hh : P.valuation h = exp l) : f * h ∈ P.stalk m ↔ f ∈ P.stalk (m - l) := by
  rw [mem_stalk, mem_stalk, map_mul, hh, exp_sub, le_div_iff₀ exp_pos]

theorem valuation_mul (hf : P.valuation f = exp l) (hh : P.valuation h = exp m) (e : l + m = r := by omega) :
    P.valuation (f * h) = exp r := by rw [map_mul, hf, hh, ← exp_add, e]

theorem valuation_pow (hf : P.valuation f = exp l) (n : ℕ) : P.valuation (f ^ n) = exp (n * l) := by
  rw [map_pow, hf, ← exp_nsmul, nsmul_eq_mul]

theorem valuation_inv {u : Eˣ} (hu : P.valuation u = exp l) : P.valuation (u⁻¹ : Eˣ) = exp (-l) := by
  rw [map_units_inv, hu, exp_neg]

theorem valuation_eq_exp (hf : P.component.restrict f ≠ 0) :
    P.valuation f = exp (-P.place.ord (P.component.restrict f)) := P.place.valuation_eq_exp hf

theorem exists_valuation_eq (hf : f ∉ P.stalk m) : ∃ l, m < l ∧ P.valuation f = exp l := by
  have : P.valuation f = _ := P.place.valuation_eq_exp (mt mem_of_restrict_eq_zero hf)
  exact ⟨_, by simpa only [mem_iff_le this, not_le] using hf, this⟩

theorem valuation_eq_of_notMem (hf : f ∈ P.stalk m) (hl : f ∉ P.stalk l) (e : m ≤ l + 1 := by omega) :
    P.valuation f = exp m := by
  obtain ⟨r, hr, e⟩ := exists_valuation_eq hl
  rw [mem_iff_le e] at hf
  rw [e]; congr 1; omega

theorem valuation_eq_of_sub_mem (hh : P.valuation h = exp m) (hf : f - h ∈ P.stalk l) (e : l < m := by omega) :
    P.valuation f = exp m :=
  hh ▸ P.valuation.map_eq_of_sub_lt ((mem_stalk.1 hf).trans_lt (hh ▸ exp_lt_exp.2 e))

theorem restrict_eq_zero (hf : ∀ m, f ∈ P.stalk m) : P.component.restrict f = 0 := by
  by_contra h
  have := (mem_iff_le (valuation_eq_exp h)).1 (hf (-P.place.ord (P.component.restrict f) - 1))
  omega

theorem ext_stalk {Q : Point k E} (H : ∀ f ∈ P.stalk 0, f ∈ Q.stalk 0) : P = Q := by
  classical
  obtain ⟨c, v⟩ := P
  obtain ⟨c', w⟩ := Q
  simp only [mem_stalk_zero] at H
  obtain rfl : c = c' := by_contra fun hc => w.ne_top <| top_unique fun a _ => by
    obtain ⟨f, hf⟩ := exists_restrict_eq (Pi.single c' a)
    simpa [hf] using H f (by simp [hf, hc])
  rw [Place.eq_of_ring_le (v := v) (w := w) (c.restrict_surjective.forall.2 H)]

variable (P) in
theorem valuation_parameter : P.valuation P.parameter = exp (-1) := by
  rw [valuation_apply, P.place.valuation_eq_exp (P.parameter.isUnit.map _).ne_zero, ord_parameter]

variable (P m) in
def power : E := (P.parameter ^ (-m) : Eˣ)

variable (P m) in
theorem valuation_power : P.valuation (P.power m) = exp m := by
  have := congrArg Units.val (map_zpow (Units.map (P.valuation : E →* ℤᵐ⁰)) P.parameter (-m))
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_zpow_eq_zpow_val, valuation_parameter] at this
  rw [power, this, ← exp_zsmul]; simp

variable (P m) in
theorem power_mem : P.power m ∈ P.stalk m := (P.valuation_power m).le

theorem power_mul_power : P.power l * P.power m = P.power (l + m) := by
  simp only [power, ← Units.val_mul, ← zpow_add, neg_add]

@[simp] theorem power_zero : P.power 0 = 1 := by simp [power]

theorem power_neg_one : P.power (-1) = P.parameter := by simp [power]

theorem power_one : P.power 1 = (P.parameter⁻¹ : Eˣ) := by simp [power]

variable (P) in
structure IsExpansion (φ : E →+* LaurentSeries k) : Prop where
  const : ∀ a, φ (algebraMap k E a) = HahnSeries.C a
  mem_stalk : ∀ f m, f ∈ P.stalk m ↔ ∀ l < -m, (φ f).coeff l = 0

theorem isExpansion_comp {φ : P.component.F →+* LaurentSeries k} (h₁ : ∀ a, φ (algebraMap k _ a) = HahnSeries.C a)
    (h₂ : ∀ f, (φ f).order = P.place.ord f) : P.IsExpansion (φ.comp (P.component.restrict : E →+* _)) := by
  refine ⟨by simpa using h₁, fun f m => ?_⟩
  by_cases hf : P.component.restrict f = 0
  · simp [mem_of_restrict_eq_zero hf, hf]
  rw [← le_order_iff (by simpa), mem_iff_le (P.place.valuation_eq_exp hf)]
  simp only [RingHom.comp_apply, h₂, RingHom.coe_coe]; omega

theorem IsExpansion.exists_lift {φ : E →+* LaurentSeries k} (H : P.IsExpansion φ) :
    ∃ ψ : P.component.F →+* LaurentSeries k, (∀ f, ψ (P.component.restrict f) = φ f) ∧
      (∀ a, ψ (algebraMap k _ a) = HahnSeries.C a) ∧ ∀ f, (ψ f).order = P.place.ord f := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : P.component.F →+* LaurentSeries k, ∀ f, ψ (P.component.restrict f) = φ f :=
    ⟨Ideal.Quotient.lift _ φ fun f hf => HahnSeries.ext <| funext fun l =>
      (H.mem_stalk f (-l - 1)).1 (mem_of_restrict_eq_zero (P.component.mem_ideal.1 hf)) l (by omega), fun _ => rfl⟩
  refine ⟨ψ, hψ, fun a => by rw [← H.const, ← hψ]; simp, P.component.restrict_surjective.forall.2 fun f => ?_⟩
  by_cases hf : P.component.restrict f = 0
  · simp [hf, Place.ord_zero]
  refine eq_of_forall_le_iff fun m => ?_
  rw [le_order_iff (by simpa), hψ, ← neg_neg m, ← H.mem_stalk, mem_iff_le (valuation_eq_exp hf)]
  omega

variable [IsAlgClosed k]

variable (P) in
theorem isExpansion_expand : P.IsExpansion P.expand :=
  have H := (P.place.exists_expansion P.ord_parameter).choose_spec
  isExpansion_comp H.1 H.2.2

theorem expand_parameter : P.expand P.parameter = HahnSeries.single 1 1 :=
  (P.place.exists_expansion P.ord_parameter).choose_spec.2.1

theorem coeff_apply : P.coeff m f = (P.expand f).coeff (-m) := rfl

theorem mem_stalk_iff : f ∈ P.stalk m ↔ ∀ l, m < l → P.coeff l f = 0 := by
  rw [P.isExpansion_expand.mem_stalk, neg_surjective.forall]; simp [coeff_apply]

theorem coeff_eq_zero (hf : f ∈ P.stalk m) (e : m < l := by omega) : P.coeff l f = 0 := mem_stalk_iff.1 hf l e

theorem coeff_congr (hf : f - h ∈ P.stalk m) (e : m < l := by omega) : P.coeff l f = P.coeff l h := by
  rw [← sub_eq_zero, ← map_sub, coeff_eq_zero hf e]

theorem mem_of_coeff (hf : f ∈ P.stalk m) (h₀ : P.coeff m f = 0) (e : m ≤ l + 1 := by omega) : f ∈ P.stalk l :=
  mem_stalk_iff.2 fun r hr => (eq_or_ne m r).elim (· ▸ h₀) fun _ => coeff_eq_zero hf

theorem valuation_eq (hf : f ∈ P.stalk m) (h₀ : P.coeff m f ≠ 0) : P.valuation f = exp m :=
  valuation_eq_of_notMem (l := m - 1) hf fun H => h₀ (coeff_eq_zero H)

theorem coeff_ne_zero (hf : P.valuation f = exp m) : P.coeff m f ≠ 0 := fun H => by
  have := (mem_iff_le hf).1 (mem_of_coeff (l := m - 1) hf.le H)
  omega

theorem coeff_mul_power : P.coeff m (f * P.power l) = P.coeff (m - l) f := by
  have := congrArg Units.val (map_zpow (Units.map (P.expand : E →* LaurentSeries k)) P.parameter (-l))
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_zpow_eq_zpow_val, expand_parameter,
    ← RatFunc.single_zpow] at this
  rw [coeff_apply, map_mul, power, this, HahnSeries.coeff_mul_single, mul_one, coeff_apply]
  congr 1; ring

@[simp] theorem coeff_algebraMap (a : k) : P.coeff m (algebraMap k E a) = if m = 0 then a else 0 := by
  simp [coeff_apply, HahnSeries.coeff_single]

@[simp] theorem coeff_one : P.coeff m 1 = if m = 0 then 1 else 0 := by simpa using P.coeff_algebraMap (m := m) 1

@[simp] theorem coeff_power : P.coeff m (P.power l) = if m = l then 1 else 0 := by
  simpa [sub_eq_zero] using P.coeff_mul_power (f := 1) (m := m) (l := l)

theorem sub_power_mem (hf : f ∈ P.stalk m) : f - P.coeff m f • P.power m ∈ P.stalk (m - 1) :=
  mem_of_coeff (sub_mem hf (Submodule.smul_mem _ _ (P.power_mem m))) (by simp)

theorem sub_eval_mem (hf : f ∈ P.stalk 0) : f - algebraMap k E (P.eval f) ∈ P.stalk (-1) := by
  simpa [Algebra.algebraMap_eq_smul_one] using sub_power_mem hf

theorem eval_eq_of_sub_mem {a : k} (hf : f - algebraMap k E a ∈ P.stalk (-1)) : P.eval f = a := by
  simpa using coeff_congr (l := 0) hf

theorem coeff_mul (hf : f ∈ P.stalk l) (hh : h ∈ P.stalk m) (e : l + m = r := by omega) :
    P.coeff r (f * h) = P.coeff l f * P.coeff m h := by
  have := coeff_eq_zero (l := r) (mul_mem (r := r - 1) hf (sub_power_mem hh))
  rw [mul_sub, map_sub, sub_eq_zero] at this
  rw [this, mul_smul_comm, map_smul, coeff_mul_power, ← e]; simp [mul_comm]

theorem coeff_pow (hf : f ∈ P.stalk l) (n : ℕ) : P.coeff (n * l) (f ^ n) = P.coeff l f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff_mul (pow_mem hf n) hf (by push_cast; ring), ih, pow_succ]

theorem eval_mul (hf : f ∈ P.stalk 0) (hh : h ∈ P.stalk 0) : P.eval (f * h) = P.eval f * P.eval h := coeff_mul hf hh

theorem eval_aeval (hf : f ∈ P.stalk 0) (p : Polynomial k) : P.eval (Polynomial.aeval f p) = p.eval (P.eval f) := by
  have := coeff_pow hf
  simp only [mul_zero] at this
  simp [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, this]

omit [IsAlgClosed k] in
theorem prod_mem {ι : Type} {s : Finset ι} {f : ι → E} (hf : ∀ i ∈ s, f i ∈ P.stalk 0) :
    ∏ i ∈ s, f i ∈ P.stalk 0 := Finset.prod_induction _ _ (fun _ _ a b => mul_mem a b) one_mem hf

theorem eval_prod {ι : Type} {s : Finset ι} {f : ι → E} (hf : ∀ i, f i ∈ P.stalk 0) :
    P.eval (∏ i ∈ s, f i) = ∏ i ∈ s, P.eval (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.prod_cons, Finset.prod_cons, eval_mul (hf i) (prod_mem fun i _ => hf i), ih]

theorem eval_eq_place (hf : f ∈ P.stalk 0) : P.eval f = P.place.eval (P.component.restrict f) := by
  rw [eq_comm, Place.eval_eq_iff _ (mem_stalk_zero.1 hf)]
  simpa using Place.mem_stalk_iff_lt.1 (sub_eval_mem hf)

variable [CharZero k]

omit [IsAlgClosed k] in
theorem IsExpansion.derivative {φ : E →+* LaurentSeries k} (H : P.IsExpansion φ)
    (hx : Transcendental k (P.component.restrict x)) (f : E) :
    LaurentSeries.derivative k (φ f) = φ (derivation k x f) * LaurentSeries.derivative k (φ x) := by
  obtain ⟨ψ, h₁, h₂, -⟩ := H.exists_lift
  simpa only [← h₁, restrict_derivation] using laurent_derivative_map (ι := .id k) ψ h₂ hx _

theorem IsExpansion.residue {φ : E →+* LaurentSeries k} (H : P.IsExpansion φ) (x f : E) :
    P.residue x f = (φ f * LaurentSeries.derivative k (φ x)).coeff (-1) := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := H.exists_lift
  simp only [← h₁]
  exact P.place.residue_eq_coeff ψ h₂ h₃ _ _

variable (P) in
def diff : Derivation k E E := derivation k (P.parameter : E)

omit [IsAlgClosed k] [CharZero k] in
variable (P) in
theorem transcendental_parameter : Transcendental k (P.component.restrict P.parameter) :=
  P.place.transcendental_of_ord_ne_zero (by simp [ord_parameter])

theorem expand_diff : P.expand (P.diff f) = LaurentSeries.derivative k (P.expand f) := by
  rw [P.isExpansion_expand.derivative P.transcendental_parameter, expand_parameter]; simp [diff]

theorem coeff_diff : P.coeff m (P.diff f) = (1 - m) * P.coeff (m - 1) f := by
  rw [coeff_apply, expand_diff, laurent_coeff_derivative, coeff_apply]; simp [neg_add_eq_sub]

theorem diff_mem (hf : f ∈ P.stalk m) : P.diff f ∈ P.stalk (m + 1) :=
  mem_stalk_iff.2 fun l hl => by rw [coeff_diff, coeff_eq_zero hf, mul_zero]

theorem diff_mem_zero (hf : f ∈ P.stalk 0) : P.diff f ∈ P.stalk 0 := by simpa using diff_mem (sub_eval_mem hf)

theorem valuation_diff_of_ne (hf : P.valuation f = exp m) (hm : m ≠ 0) : P.valuation (P.diff f) = exp (m + 1) :=
  valuation_eq (diff_mem hf.le) (by simp [coeff_diff, hm, coeff_ne_zero hf])

theorem residue_eq : P.residue x f = P.coeff 1 (f * P.diff x) := by
  rw [P.isExpansion_expand.residue, coeff_apply, map_mul, expand_diff]

section nonconstant
variable (hx : IsNonconstant k x)
include hx

omit [IsAlgClosed k] in
variable (P) in
theorem derivation_mul_diff (f : E) : derivation k x f * P.diff x = P.diff f :=
  ext_restrict k fun c => by simpa [diff] using derivative_mul_derivative (hx c) _ _

variable (P) in
theorem valuation_diff : P.valuation (P.diff x) = exp (-P.ordDiff x) := by
  rw [valuation_apply, diff, restrict_derivation, ordDiff, canonicalDivisor_apply _ P.ord_parameter,
    Place.valuation_eq_exp _ ((derivative_ne_zero_iff P.transcendental_parameter).2 (hx _))]

theorem ordDiff_eq (H : P.valuation x = exp m) (hm : m ≠ 0) : P.ordDiff x = -m - 1 := by
  have := exp_injective ((P.valuation_diff hx).symm.trans (valuation_diff_of_ne H hm))
  omega

theorem ordDiff_nonneg (hP : x ∈ P.stalk 0) : 0 ≤ P.ordDiff x := by
  simpa using (mem_iff_le (P.valuation_diff hx)).1 (diff_mem_zero hP)

theorem mem_of_ordDiff (H : -1 ≤ P.ordDiff x) : x ∈ P.stalk 0 := by
  by_contra hP
  obtain ⟨l, hl, e⟩ := exists_valuation_eq hP
  have := ordDiff_eq hx e hl.ne'
  omega

theorem derivation_mem (hf : f ∈ P.stalk m) : derivation k x f ∈ P.stalk (m + 1 + P.ordDiff x) := by
  rw [← sub_neg_eq_add, ← mul_mem_iff (P.valuation_diff hx), P.derivation_mul_diff hx]; exact diff_mem hf

theorem derivation_mem_ordDiff (hf : f ∈ P.stalk 0) : derivation k x f ∈ P.stalk (P.ordDiff x) := by
  simpa using derivation_mem hx (sub_eval_mem hf)

theorem valuation_derivation (hf : P.valuation f = exp m) (hm : m ≠ 0) :
    P.valuation (derivation k x f) = exp (m + 1 + P.ordDiff x) := by
  rw [← sub_neg_eq_add, exp_sub, eq_div_iff exp_ne_zero, ← P.valuation_diff hx, ← map_mul,
    P.derivation_mul_diff hx, valuation_diff_of_ne hf hm]

theorem valuation_sub_eval (hP : x ∈ P.stalk 0) :
    P.valuation (x - algebraMap k E (P.eval x)) = exp (-(P.ordDiff x + 1)) := by
  obtain ⟨m, e⟩ : ∃ m, P.valuation (x - algebraMap k E (P.eval x)) = exp m :=
    ⟨_, P.place.valuation_eq_exp (by
      simpa using ((hx.isUnit_aeval (Polynomial.X_sub_C_ne_zero (P.eval x))).map P.component.restrict).ne_zero)⟩
  have hm := (mem_iff_le e).1 (sub_eval_mem hP)
  have := valuation_diff_of_ne e (by omega)
  rw [map_sub, Derivation.map_algebraMap, sub_zero, P.valuation_diff hx, exp_inj] at this
  rw [e, exp_inj]; omega

open Polynomial in
theorem valuation_aeval (hP : x ∈ P.stalk 0) {p : k[X]} (hp : p ≠ 0) :
    P.valuation (aeval x p) = exp (-(p.rootMultiplicity (P.eval x) * (P.ordDiff x + 1))) := by
  conv_lhs => rw [← p.pow_mul_divByMonic_rootMultiplicity_eq (P.eval x), map_mul, map_pow, map_sub, aeval_X, aeval_C]
  exact valuation_mul (valuation_pow (valuation_sub_eval hx hP) _) (valuation_eq (aeval_mem hP _)
    ((eval_aeval hP _).trans_ne (eval_divByMonic_pow_rootMultiplicity_ne_zero _ hp))) (by ring)

open Polynomial in
theorem aeval_mem_of_isRoot (hP : x ∈ P.stalk 0) {p : k[X]} (hp : p.IsRoot (P.eval x)) :
    aeval x p ∈ P.stalk (-(P.ordDiff x + 1)) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hp
  rw [map_mul, map_sub, aeval_X, aeval_C]
  exact mul_mem (valuation_sub_eval hx hP).le (aeval_mem hP q)

theorem residue_eq_zero (hf : f ∈ P.stalk (P.ordDiff x)) : P.residue x f = 0 := by
  rw [residue_eq, coeff_eq_zero (mul_mem (r := 0) hf (P.valuation_diff hx).le)]

theorem residue_eq_mul (hf : f ∈ P.stalk (P.ordDiff x + 1)) :
    P.residue x f = P.coeff (P.ordDiff x + 1) f * P.coeff (-P.ordDiff x) (P.diff x) := by
  rw [residue_eq, coeff_mul hf (P.valuation_diff hx).le]

theorem residue_ne_zero (hf : P.valuation f = exp (P.ordDiff x + 1)) : P.residue x f ≠ 0 := by
  rw [residue_eq_mul hx hf.le]; exact mul_ne_zero (coeff_ne_zero hf) (coeff_ne_zero (P.valuation_diff hx))

theorem residue_mul (hf : f ∈ P.stalk (P.ordDiff x + 1)) (hh : h ∈ P.stalk 0) :
    P.residue x (f * h) = P.residue x f * P.eval h := by
  rw [residue_eq_mul hx (mul_mem hf hh), residue_eq_mul hx hf, coeff_mul hf hh]; ring

open Polynomial in
theorem eval_aeval_mul (hP : x ∈ P.stalk 0) (hf : f ∈ P.stalk (P.ordDiff x + 1)) {p : k[X]}
    (hp : p.IsRoot (P.eval x)) :
    (P.ordDiff x + 1 : k) * P.eval (aeval x p * f) = p.derivative.eval (P.eval x) * P.residue x f := by
  have := P.coeff_diff (f := aeval x p) (m := -P.ordDiff x)
  rw [Derivation.map_aeval, smul_eq_mul, coeff_mul (aeval_mem hP _) (P.valuation_diff hx).le, ← neg_add'] at this
  rw [coeff_mul (aeval_mem_of_isRoot hx hP hp) hf, residue_eq_mul hx hf, ← eval_aeval hP]
  push_cast at this
  linear_combination -P.coeff (P.ordDiff x + 1) f * this

theorem iteratedResidue_one (hf : f ∈ P.stalk (P.ordDiff x + 1)) : P.iteratedResidue x 1 f = P.residue x f := by
  rw [residue_eq_mul hx hf]; simp [iteratedResidue, diff, mul_comm]

theorem iteratedResidue_eq_zero_iff {n : ℕ} :
    P.iteratedResidue x n f = 0 ↔ P.coeff (n * (P.ordDiff x + 1)) f = 0 :=
  mul_eq_zero_iff_left (pow_ne_zero _ (coeff_ne_zero (P.valuation_diff hx)))

end nonconstant

@[simp] theorem iteratedResidue_zero : P.iteratedResidue x 0 = P.eval := by simp [iteratedResidue]

theorem iteratedResidue_mul {a b : ℕ} (hf : f ∈ P.stalk (a * (P.ordDiff x + 1)))
    (hh : h ∈ P.stalk (b * (P.ordDiff x + 1))) :
    P.iteratedResidue x (a + b) (f * h) = P.iteratedResidue x a f * P.iteratedResidue x b h := by
  simp only [iteratedResidue, LinearMap.smul_apply, smul_eq_mul]
  rw [coeff_mul hf hh (by push_cast; ring)]; ring

section ofPlace
variable {K : Type} [Field K] [Algebra k K] [IsFunctionField k K] (π : E →ₐ[k] K) (hπ : Function.Surjective π)
  (v : Place k K)

omit [IsAlgClosed k] [CharZero k] in
theorem mem_stalk_ofPlace : f ∈ (ofPlace π hπ v).stalk m ↔ π f ∈ v.stalk m := by
  rw [mem_stalk, valuation_ofPlace]; rfl

omit [CharZero k] in
theorem eval_ofPlace (hf : π f ∈ v.ring) : (ofPlace π hπ v).eval f = v.eval (π f) :=
  eval_eq_of_sub_mem <| by simpa [mem_stalk_ofPlace, Place.mem_stalk_iff_lt] using (v.eval_eq_iff hf).1 rfl

theorem residue_ofPlace (x f : E) : (ofPlace π hπ v).residue x f = v.residue (π x) (π f) := by
  have := Place.residue_map (Component.equivOfHom π hπ).toAlgHom v ((Component.ofHom π hπ).restrict x)
    ((Component.ofHom π hπ).restrict f)
  rw [Place.ramificationIndex_eq_one_of_surjective (AlgEquiv.surjective _), Nat.cast_one, one_mul] at this
  exact this.symm

theorem ordDiff_ofPlace (hx : IsNonconstant k x) : (ofPlace π hπ v).ordDiff x = canonicalDivisor k (π x) v := by
  have := canonicalDivisor_map (Component.equivOfHom π hπ).toAlgHom (hx _) v
  rw [Place.ramificationIndex_eq_one_of_surjective (AlgEquiv.surjective _), Nat.cast_one, one_mul] at this
  exact (add_right_cancel this).symm

end ofPlace

variable {G : Type} [Group G] [MulSemiringAction G E] [SMulCommClass G k E] (γ : G)

omit [IsAlgClosed k] [CharZero k] in
theorem smul_mem_iff : γ • f ∈ P.stalk m ↔ f ∈ (γ⁻¹ • P).stalk m := by simp

omit [CharZero k] in
theorem smul_coeff (hf : f ∈ P.stalk m) : (γ • P).coeff m (γ • f) = P.coeff m f * (γ • P).coeff m (γ • P.power m) := by
  rw [← smul_eq_mul, ← map_smul, ← smul_comm γ]
  exact coeff_congr (m := m - 1) (by simpa [← smul_sub] using sub_power_mem hf)

omit [CharZero k] in
theorem smul_eval (hf : f ∈ P.stalk 0) : (γ • P).eval (γ • f) = P.eval f := by simpa using smul_coeff γ hf

variable (P) in
theorem smul_residue (x f : E) : (γ • P).residue x f = P.residue (γ⁻¹ • x) (γ⁻¹ • f) := residue_ofPlace ..

variable (P) in
theorem smul_ordDiff (hx : IsNonconstant k x) : (γ • P).ordDiff x = P.ordDiff (γ⁻¹ • x) := ordDiff_ofPlace _ _ _ hx

end Point
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
