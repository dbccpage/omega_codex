import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Weierstrass
import Gln.ForMathlib.Compatibility.ShortNames
noncomputable section
open Filter Topology PowerSeries PeriodPair
open scoped Nat
namespace ArtinSoluble.L.Op.EllipticFunctions.CMCurveConjugates
open WeierstrassTaylor
variable {τ : ℂ ≃+* ℂ} {f f' g g' : ℂ → ℂ} {z z' a a' c : ℂ} {L L' : PeriodPair}

def AnalyticFunctionsAtZero : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  neg_mem' := AnalyticAt.neg

theorem an (F : AnalyticFunctionsAtZero) : AnalyticAt ℂ F.1 0 := F.2

def tay : AnalyticFunctionsAtZero →+* ℂ⟦X⟧ := .mk' ⟨⟨fun f => .mk fun n => iteratedDeriv n f.1 0 / n !, by ext (_ | n) <;> simp [Pi.one_def, iteratedDeriv_const]⟩, fun f g => by
    ext n
    simp only [coeff_mk, coeff_mul, Subring.coe_mul, iteratedDeriv_mul (an f).contDiffAt (an g).contDiffAt, Finset.sum_div,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i h => ?_
    have : (n ! : ℂ) ≠ 0 := mod_cast n.factorial_ne_zero
    rw [Nat.cast_choose ℂ (Finset.mem_range_succ_iff.1 h)]; field_simp⟩
  fun f g => by ext n; simp [iteratedDeriv_add (an f).contDiffAt (an g).contDiffAt, add_div]

theorem coeff_tay (F : AnalyticFunctionsAtZero) (n) : coeff n (tay F) = iteratedDeriv n F.1 0 / n ! := coeff_mk n fun n => iteratedDeriv n F.1 0 / (n ! : ℂ)
def cs (c : ℂ) : AnalyticFunctionsAtZero := ⟨fun _ => c, analyticAt_const⟩
def xx : AnalyticFunctionsAtZero := ⟨fun w => w, analyticAt_id⟩
def dd (F : AnalyticFunctionsAtZero) : AnalyticFunctionsAtZero := ⟨deriv F.1, (an F).deriv⟩
@[simp] theorem tay_cs : tay (cs c) = .C c := by ext (_ | n) <;> rw [coeff_tay] <;> simp [cs, iteratedDeriv_const]
@[simp] theorem taylor_coordinate_eq_X : tay xx = X := by ext (_ | _ | n) <;> rw [coeff_tay] <;> simp [xx, iteratedDeriv_succ', coeff_X]
@[simp] theorem taylor_derivative (F) : tay (dd F) = CompatibilityTheory.PowerSeries.derivative ℂ (tay F) := by
  ext n
  have := Nat.cast_add_one_ne_zero (R := ℂ) n
  simp [coeff_derivative, coeff_tay, iteratedDeriv_succ', dd, Nat.factorial_succ]; field_simp

theorem tay_eq {F G : AnalyticFunctionsAtZero} : tay F = tay G ↔ F.1 =ᶠ[𝓝[≠] 0] G.1 := by
  rw [(an F).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (an G).continuousAt]
  simp only [PowerSeries.ext_iff, coeff_tay]
  refine ⟨fun h => ?_, fun h n => by rw [h.iteratedDeriv_eq]⟩
  filter_upwards [(an F).hasFPowerSeriesAt.eventually_hasSum_sub, (an G).hasFPowerSeriesAt.eventually_hasSum_sub] with w a b
  simp only [h] at a
  exact a.unique b

variable (τ f f') in
def HasConjugateLaurentSeries : Prop := ∃ (n : ℕ) (F F' : AnalyticFunctionsAtZero), (tay F).map (τ : ℂ →+* ℂ) = tay F' ∧ ∀ᶠ w in 𝓝[≠] 0, F.1 w = w ^ n * f w ∧ F'.1 w = w ^ n * f' w

theorem deriv_num {n : ℕ} {F : AnalyticFunctionsAtZero} (h : ∀ᶠ w in 𝓝[≠] 0, F.1 w = w ^ n * f w) : ∀ᶠ w in 𝓝[≠] 0, (xx * dd F - n * F).1 w = w ^ (n + 1) * deriv f w := by
  have e : f =ᶠ[𝓝[≠] 0] fun w => F.1 w / w ^ n := by filter_upwards [h, self_mem_nhdsWithin] with w h (n : w ≠ 0); simp [h, n]
  filter_upwards [e.nhdsNE_deriv, self_mem_nhdsWithin, nhdsWithin_le_nhds (an F).eventually_analyticAt] with w e (w0 : w ≠ 0) (a : AnalyticAt ℂ _ w)
  rw [e, (a.differentiableAt.hasDerivAt.fun_div (hasDerivAt_pow n w) (pow_ne_zero n w0)).deriv]
  cases n <;> simp [xx, dd]
  field_simp; ring

namespace HasConjugateLaurentSeries
theorem const (c : ℂ) : HasConjugateLaurentSeries τ (fun _ => c) fun _ => τ c := ⟨0, cs c, cs (τ c), by simp, by simp [cs]⟩
theorem symm : HasConjugateLaurentSeries τ f f' → HasConjugateLaurentSeries τ.symm f' f := fun ⟨n, F, F', e, h⟩ => ⟨n, F', F, by ext; simp [← e], h.mono fun _ => .symm⟩
theorem congr : HasConjugateLaurentSeries τ f f' → (∀ᶠ w in 𝓝[≠] 0, f w = g w ∧ f' w = g' w) → HasConjugateLaurentSeries τ g g' := fun ⟨n, F, F', e, h⟩ k =>
  ⟨n, F, F', e, (h.and k).mono fun _ h => by simp only [h, and_self]⟩
theorem mul : HasConjugateLaurentSeries τ f f' → HasConjugateLaurentSeries τ g g' → HasConjugateLaurentSeries τ (fun w => f w * g w) fun w => f' w * g' w := fun ⟨n, F, F', a, h⟩ ⟨m, G, G', b, k⟩ =>
  ⟨n + m, F * G, F' * G', by simp [a, b], (h.and k).mono fun _ h => by simp [h, pow_add, mul_mul_mul_comm]⟩
theorem add : HasConjugateLaurentSeries τ f f' → HasConjugateLaurentSeries τ g g' → HasConjugateLaurentSeries τ (fun w => f w + g w) fun w => f' w + g' w := fun ⟨n, F, F', a, h⟩ ⟨m, G, G', b, k⟩ =>
  ⟨n + m, xx ^ m * F + xx ^ n * G, xx ^ m * F' + xx ^ n * G', by simp [a, b], (h.and k).mono fun _ h => by simp [h, xx]; constructor <;> ring⟩
theorem poly (h : HasConjugateLaurentSeries τ f f') (P : Polynomial ℂ) : HasConjugateLaurentSeries τ (fun w => P.eval (f w)) fun w => (P.map (τ : ℂ →+* ℂ)).eval (f' w) := by
  induction P using Polynomial.induction_on with
  | C a => simpa using const a
  | add _ _ a b => simpa using a.add b
  | monomial n c a => simpa [pow_succ, mul_assoc] using a.mul h
theorem der : HasConjugateLaurentSeries τ f f' → HasConjugateLaurentSeries τ (deriv f) (deriv f') := fun ⟨n, F, F', e, h⟩ =>
  ⟨n + 1, _, _, by simp [← e]; ext; simp [coeff_derivative], (deriv_num (h.mono fun _ h => h.1)).and (deriv_num (h.mono fun _ h => h.2))⟩

theorem scale (h : HasConjugateLaurentSeries τ f f') (c0 : c ≠ 0) : HasConjugateLaurentSeries τ (fun w => f (c * w)) fun w => f' (τ c * w) := by
  obtain ⟨n, F, F', e, h⟩ := h
  have k (c : ℂ) (F : AnalyticFunctionsAtZero) : ∃ G : AnalyticFunctionsAtZero, (∀ w, G.1 w = F.1 (c * w)) ∧ ∀ n, coeff n (tay G) = c ^ n * coeff n (tay F) := by
    refine ⟨⟨fun w => F.1 (c * w), (an F).comp_of_eq (f := (c * ·)) (by fun_prop) (mul_zero c)⟩, fun _ => rfl, fun n => ?_⟩
    suffices iteratedDeriv n (fun w => F.1 (c * w)) = fun w => c ^ n * iteratedDeriv n F.1 (c * w) by simp only [coeff_tay, this, mul_zero, mul_div]
    induction n with
    | zero => simp
    | succ n ih => simp only [iteratedDeriv_succ, ih, deriv_const_mul_field', deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc]
  choose S v t using k
  refine ⟨n, cs (c ^ n)⁻¹ * S c F, cs (τ c ^ n)⁻¹ * S (τ c) F', by ext; simp [t, ← e], ?_⟩
  have u {c : ℂ} (c0 : c ≠ 0) : Tendsto (c * ·) (𝓝[≠] 0) (𝓝[≠] 0) := by simpa using tendsto_scale 0 c0
  filter_upwards [(u c0).eventually h, (u ((map_ne_zero τ).2 c0)).eventually h] with w a b
  simp [cs, v, a, b, mul_pow, mul_assoc, c0]

theorem unique : HasConjugateLaurentSeries τ f f' → HasConjugateLaurentSeries τ g g' → f =ᶠ[𝓝[≠] 0] g → f' =ᶠ[𝓝[≠] 0] g' := fun ⟨n, F, F', a, h⟩ ⟨m, G, G', b, k⟩ e => by
  have e : tay (xx ^ m * F) = tay (xx ^ n * G) := tay_eq.2 (((h.and k).and e).mono fun _ h => by simp [xx, h, mul_left_comm])
  have e : tay (xx ^ m * F') = tay (xx ^ n * G') := by simpa [a, b] using congrArg (PowerSeries.map (τ : ℂ →+* ℂ)) e
  filter_upwards [tay_eq.1 e, h, k, self_mem_nhdsWithin] with w e h k (n : w ≠ 0)
  simpa [xx, h, k, mul_left_comm, n] using e

theorem tay_map {F F' : AnalyticFunctionsAtZero} : HasConjugateLaurentSeries τ F F' → (tay F).map (τ : ℂ →+* ℂ) = tay F' := fun ⟨n, G, G', e, h⟩ => by
  rw [(tay_eq (G := xx ^ n * F)).2 (h.mono fun _ h => h.1), (tay_eq (G := xx ^ n * F')).2 (h.mono fun _ h => h.2)] at e
  simpa using e

theorem cancel (h : HasConjugateLaurentSeries τ (fun w => f w * g w) fun w => f' w * g' w) (k : HasConjugateLaurentSeries τ g g') (a : MeromorphicAt f 0) (b : MeromorphicAt f' 0)
    (ne : ∀ᶠ w in 𝓝[≠] 0, g w ≠ 0) : HasConjugateLaurentSeries τ f f' := by
  obtain ⟨n, F, F', e⟩ : ∃ (n : ℕ) (F F' : AnalyticFunctionsAtZero), ∀ w, F.1 w = w ^ n * f w ∧ F'.1 w = w ^ n * f' w :=
    let ⟨n, a⟩ := a; let ⟨m, b⟩ := b
    ⟨n + m, xx ^ m * ⟨_, a⟩, xx ^ n * ⟨_, b⟩, fun w => by constructor <;> change w ^ _ * ((w - 0) ^ _ * _) = _ <;> ring⟩
  obtain ⟨m, G, G', t, k⟩ := k
  have x : HasConjugateLaurentSeries τ (· ^ (n + m)) (· ^ (n + m)) := ⟨0, xx ^ (n + m), xx ^ (n + m), by simp, by simp [xx]⟩
  have h := tay_map (F := F * G) (F' := F' * G') ((x.mul h).congr (k.mono fun w k => by simp [k, e, pow_add, mul_mul_mul_comm]))
  simp only [map_mul, ← t] at h
  refine ⟨n, F, F', mul_right_cancel₀ ((map_ne_zero_iff _ (PowerSeries.map_injective _ τ.injective)).2 fun z => ?_) h, .of_forall e⟩
  obtain ⟨w, ⟨z, k⟩, a, b⟩ := (((tay_eq.1 (z.trans tay.map_zero.symm)).and k).and (ne.and self_mem_nhdsWithin)).exists
  exact mul_ne_zero (pow_ne_zero _ b) a (k.1.symm.trans z)
end HasConjugateLaurentSeries

variable (τ L L' z z') in
def Rel : Prop := HasConjugateLaurentSeries τ (fun w => ℘[L] (w + z)) fun w => ℘[L'] (w + z')

theorem eq_of_step {s t : ℂ⟦X⟧} (h : ∀ (n : ℕ) d, s = t + X ^ n * d → constantCoeff d = 0) : s = t :=
  sub_eq_zero.1 (constantCoeff_divXPowOrder_eq_zero_iff.1 (h _ _ (sub_eq_iff_eq_add'.1 X_pow_order_mul_divXPowOrder.symm)))

theorem const_tay (F : AnalyticFunctionsAtZero) : constantCoeff (tay F) = F.1 0 := by simpa using coeff_tay F 0

def wp (h : z ∉ L.lattice) : AnalyticFunctionsAtZero := ⟨fun w => ℘[L] (w + z), (L.analyticOnNhd_weierstrassP z h).comp_of_eq (f := (· + z)) (by fun_prop) (zero_add z)⟩

theorem coeff_wp (h : z ∉ L.lattice) (n) : coeff n (tay (wp h)) = iteratedDeriv n ℘[L] z / n ! := by
  simp only [coeff_tay, wp, iteratedDeriv_comp_add_const, zero_add]

theorem ode (h : z ∉ L.lattice) : 2 * CompatibilityTheory.PowerSeries.derivative ℂ (CompatibilityTheory.PowerSeries.derivative ℂ (tay (wp h))) = 12 * tay (wp h) ^ 2 - .C L.g₂ := by
  have e : tay (dd (wp h) ^ 2) = tay (cs 4 * wp h ^ 3 - cs L.g₂ * wp h - cs L.g₃) := tay_eq.2 (((gen_notMem L).shift z 0).mono fun w h => by
    simpa [dd, wp, cs, deriv_comp_add_const] using L.derivWeierstrassP_sq _ h)
  refine mul_left_cancel₀ (a := CompatibilityTheory.PowerSeries.derivative ℂ (tay (wp h))) (fun n => ?_) ?_
  · rw [map_pow, taylor_derivative, n, zero_pow two_ne_zero, ← tay.map_zero, tay_eq] at e
    obtain ⟨w, a, b⟩ := (e.and ((gen_ne (ell_wp (L := L)).mero (z := 0) (by simp [reg_wp])
      (Cubic.ne_zero_of_a_ne_zero (P := ⟨4, 0, -L.g₂, -L.g₃⟩) (by simp))).shift z 0)).exists
    exact b (by simpa [Cubic.toPoly, cs, wp, sub_eq_add_neg] using a.symm)
  · have e := congrArg (CompatibilityTheory.PowerSeries.derivative ℂ) e
    simp at e
    rw [map_ofNat] at e; linear_combination e

variable (τ L L') in
structure Pair : Prop where
  two : τ L.g₂ = L'.g₂
  three : τ L.g₃ = L'.g₃

namespace Pair
variable (P : Pair τ L L')
include P

theorem symm : Pair τ.symm L' L := ⟨by simp [← P.two], by simp [← P.three]⟩

theorem zero : Rel τ 0 0 L L' := by
  have k (L : PeriodPair) : ∃ H : AnalyticFunctionsAtZero, constantCoeff (tay H) = 1 ∧ (∀ᶠ w in 𝓝[≠] 0, H.1 w = w ^ 2 * ℘[L] w) ∧
      tay ((xx * dd H - (2 : ℕ) * H) ^ 2) = tay (4 * H ^ 3 - cs L.g₂ * xx ^ 4 * H - cs L.g₃ * xx ^ 6) := by
    obtain ⟨H, e⟩ : ∃ H : AnalyticFunctionsAtZero, ∀ w, H.1 w = w ^ 2 * L.weierstrassPExcept 0 w + 1 := ⟨xx ^ 2 * ⟨_, L.analyticAt_weierstrassPExcept 0⟩ + 1, fun _ => rfl⟩
    have h : ∀ᶠ w in 𝓝[≠] 0, H.1 w = w ^ 2 * ℘[L] w := eventually_nhdsWithin_of_forall fun w (n : w ≠ 0) => by
      simp [e, ← L.weierstrassPExcept_add 0, mul_add, n]
    refine ⟨H, by simp [const_tay, e], h, tay_eq.2 ?_⟩
    filter_upwards [h, deriv_num h, gen_notMem L 0] with w a b n
    change (xx * dd H - (2 : ℕ) * H).1 w ^ 2 = 4 * H.1 w ^ 3 - L.g₂ * w ^ 4 * H.1 w - L.g₃ * w ^ 6
    rw [a, b, mul_pow, deriv_weierstrassP, L.derivWeierstrassP_sq w n]; ring
  obtain ⟨H, c, v, a⟩ := k L
  obtain ⟨K, c', v', b⟩ := k L'
  refine ⟨2, H, K, eq_of_step fun n d e => ?_, by simpa only [add_zero] using v.and v'⟩
  have a := congrArg (PowerSeries.map (τ : ℂ →+* ℂ)) a
  have D : (CompatibilityTheory.PowerSeries.derivative ℂ (tay H)).map (τ : ℂ →+* ℂ) = CompatibilityTheory.PowerSeries.derivative ℂ ((tay H).map (τ : ℂ →+* ℂ)) := by ext; simp [coeff_derivative]
  simp [map_ofNat, P.two, P.three, D] at a b
  have c : constantCoeff ((tay H).map (τ : ℂ →+* ℂ)) = 1 := (congrArg τ c).trans τ.map_one
  generalize (tay H).map (τ : ℂ →+* ℂ) = s, tay K = t at a b c c' e
  have e' : X * CompatibilityTheory.PowerSeries.derivative ℂ s = X * CompatibilityTheory.PowerSeries.derivative ℂ t + X ^ n * ((n : ℂ⟦X⟧) * d + X * CompatibilityTheory.PowerSeries.derivative ℂ d) := by cases n <;> simp [e] <;> ring
  have : ((n : ℂ⟦X⟧) * d + X * CompatibilityTheory.PowerSeries.derivative ℂ d - 2 * d) * (X * CompatibilityTheory.PowerSeries.derivative ℂ s + X * CompatibilityTheory.PowerSeries.derivative ℂ t - 2 * (s + t)) =
      d * (4 * (s ^ 2 + s * t + t ^ 2) - PowerSeries.C L'.g₂ * X ^ 4) := mul_left_cancel₀ (pow_ne_zero n X_ne_zero) (by
    rw [e', e] at a ⊢; linear_combination a - b)
  have := congrArg constantCoeff this
  simp [map_ofNat, c, c'] at this
  exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero n) (by linear_combination -this / 4)

theorem of_mem (h : z ∈ L.lattice) (h' : z' ∈ L'.lattice) : Rel τ z z' L L' := by
  simpa only [Rel, add_zero, L.weierstrassP_add_coe _ ⟨z, h⟩, L'.weierstrassP_add_coe _ ⟨z', h'⟩] using P.zero

theorem mem (r : Rel τ z z' L L') (h : z ∈ L.lattice) : z' ∈ L'.lattice := by_contra fun n =>
  reg_wp.1 (reg_shift.1 ((reg (an (wp n))).imp fun _ t => t.congr' (HasConjugateLaurentSeries.unique r (P.of_mem h (zero_mem _)) .rfl))) (by simp)

theorem total (z : ℂ) : ∃ z', Rel τ z z' L L' := by
  by_cases h : z ∈ L.lattice
  · exact ⟨0, P.of_mem h (zero_mem _)⟩
  obtain ⟨z', h', e0, e1⟩ : ∃ z' ∉ L'.lattice, ℘[L'] z' = τ (℘[L] z) ∧ ℘'[L'] z' = τ (℘'[L] z) := by
    obtain ⟨w, n, e⟩ := wp_surj L' (τ (℘[L] z))
    obtain k | k := eq_or_eq_neg_of_sq_eq_sq (℘'[L'] w) (τ (℘'[L] z)) (by
      rw [← map_pow, L.derivWeierstrassP_sq z h, L'.derivWeierstrassP_sq w n]; simp [e, P.two, P.three, map_ofNat])
    exacts [⟨w, n, e, k⟩, ⟨-w, by simp [n, e, k]⟩]
  refine ⟨z', 0, wp h, wp h', ?_, by simp [wp]⟩
  ext n
  rw [coeff_map, RingHom.coe_coe]
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain _ | _ | n := n
  · simp [coeff_wp, e0, -coeff_zero_eq_constantCoeff]
  · simp [coeff_wp, e1]
  have a := congrArg (τ <| coeff n ·) (ode h)
  have b := congrArg (coeff n) (ode h')
  have s : τ (coeff n (tay (wp h) ^ 2)) = coeff n (tay (wp h') ^ 2) := by
    rw [sq, sq, coeff_mul, coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun i h => by simp at h; rw [map_mul, ih _ (by omega), ih _ (by omega)]
  simp only [← map_ofNat (PowerSeries.C (R := ℂ)), map_sub, coeff_C_mul, coeff_derivative, coeff_C] at a b
  simp only [map_mul, map_ofNat, s, apply_ite τ, P.two, map_zero, ← b] at a
  simpa [Nat.cast_add_one_ne_zero, -Nat.cast_add] using a

theorem spread (e : IsEll L f) (m : Meromorphic f') (h : HasConjugateLaurentSeries τ f f') (r : Rel τ z z' L L') : HasConjugateLaurentSeries τ (fun w => f (w + z)) fun w => f' (w + z') := by
  obtain ⟨Q, ⟨Q0, -⟩, k⟩ := e.exists_den
  obtain ⟨A, B, k⟩ := (e.mul (ell_wp.poly Q)).exists_poly k
  have o : HasConjugateLaurentSeries τ ℘[L] ℘[L'] := by simpa only [Rel, add_zero] using P.zero
  have W := ell_wp (L := L')
  have k' := gen_eq (m.fun_mul (W.poly _).mero) ((W.poly _).add (W.deriv.mul (W.poly _))).mero
    ((h.mul (o.poly Q)).unique ((o.poly A).add (o.der.mul (o.poly B))) (by rw [deriv_weierstrassP]; exact k 0))
  refine HasConjugateLaurentSeries.cancel (((HasConjugateLaurentSeries.poly r A).add ((HasConjugateLaurentSeries.der r).mul (HasConjugateLaurentSeries.poly r B))).congr ?_) (HasConjugateLaurentSeries.poly r Q) ((e.shift z).mero 0)
    ((m _).comp_analyticAt (g := (· + z')) (by fun_prop)) ((gen_ne (ell_wp (L := L)).mero (z := 0) (by simp [reg_wp]) Q0).shift z 0)
  filter_upwards [k.shift z 0, k'.shift z' 0] with w a b
  simp only [a, b, deriv_comp_add_const, deriv_weierstrassP, and_self]

theorem add (r : Rel τ z z' L L') (s : Rel τ a a' L L') : Rel τ (z + a) (z' + a') L L' := by
  simpa only [Rel, add_assoc] using P.spread (ell_wp.shift a) (ell_wp.shift a').mero s r

theorem smul (h : ∀ l ∈ L.lattice, c * l ∈ L.lattice) (r : Rel τ z z' L L') : Rel τ (c * z) (τ c * z') L L' := by
  obtain rfl | c0 := eq_or_ne c 0
  · simpa using P.zero
  have o : HasConjugateLaurentSeries τ ℘[L] ℘[L'] := by simpa only [Rel, add_zero] using P.zero
  simpa [Rel, mul_add, c0] using (P.spread (f' := fun w => ℘[L'] (τ c * w)) (ell_wp.scale c0 h)
    (fun _ => (ell_wp.mero _).comp_analyticAt (g := (τ c * ·)) (by fun_prop)) (o.scale c0) r).scale (inv_ne_zero c0)

theorem sum (r : Rel τ z z' L L') (h : z ∉ L.lattice) {n : ℕ} (hn : 3 ≤ n) : τ (L.sumInvPow z n) = L'.sumInvPow z' n := by
  have h' := mt (P.symm.mem (HasConjugateLaurentSeries.symm r)) h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := congrArg (coeff (n + 1)) (HasConjugateLaurentSeries.tay_map (F := wp h) (F' := wp h') r)
  rw [coeff_map, coeff_wp, coeff_wp, ← L.weierstrassPExcept_of_notMem z h, ← L'.weierstrassPExcept_of_notMem z' h'] at e
  simpa [iteratedDeriv_weierstrassPExcept_self, Nat.factorial_ne_zero] using e

end Pair
end ArtinSoluble.L.Op.EllipticFunctions.CMCurveConjugates
