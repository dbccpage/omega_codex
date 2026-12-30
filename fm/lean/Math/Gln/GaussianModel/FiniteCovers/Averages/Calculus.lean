import Gln.GaussianModel.FiniteCovers.Averages.MixedMarkingFamily

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.SlidingFunctions MeasureTheory

theorem IsAverage.smul {L : Lin} [World L] {g : L.SubspaceFlag → ℝ} {Y : L.SubspaceFlag} {c : ℝ} (h : IsAverage g Y) (p : 0 ≤ c) (e : g (c • Y) = c * g Y) :
    IsAverage (c * g ·) (c • Y) := ⟨by simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite,
  fun f => pair_smul_left Y _ p ▸ mul_le_mul_of_nonneg_left (h.le f) p, by rw [e, h.eq, Flag.norm_smul _ p]; ring⟩

theorem Averages.bddReal_sum {α ι : Type*} [MeasurableSpace α] {s : Finset ι} {f : ι → α → ℝ} (h : ∀ i, BddReal (f i)) : BddReal (∑ i ∈ s, f i ·) := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ _ (fun _ _ => BddReal.add) (.const 0) fun i _ => h i

theorem Averages.confined_sum {Z : Flow} {ι : Type*} {s : Finset ι} {f : ι → Z → ℝ} (h : ∀ i, Confined (f i)) : Confined (∑ i ∈ s, f i ·) := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ _ (fun _ _ => Confined.add) .zero fun i _ => h i

theorem Averages.stronglyMeasurable_pi {α ι X : Type*} [MeasurableSpace α] [Finite ι] [TopologicalSpace X] {f : α → ι → X}
    (h : ∀ i, StronglyMeasurable (f · i)) : StronglyMeasurable f :=
  ⟨fun n => ⟨fun x i => (h i).approx n x, fun y => by simpa [Set.preimage, funext_iff, Set.ofPred_forall] using MeasurableSet.iInter fun i => ((h i).approx n).measurableSet_fiber (y i),
    (Set.Finite.pi fun i => ((h i).approx n).finite_range).subset (Set.range_subset_iff.2 fun x i _ => ⟨x, rfl⟩)⟩, fun x => tendsto_pi_nhds.2 fun i => (h i).tendsto_approx x⟩

end FiniteCoverTheory

namespace GaussianFoundations.SlidingFunctions.Frobenius
open FiniteCoverTheory FiniteCoverTheory.Averages GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Filter Real Set
open Integers (PrimePlace placesOver)
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} (T : Frobenius D Z) (W : Loads Z ι)

section
variable {f g : ι → Z → ℝ} {B : ℝ} (z : Z)
theorem burden_nonneg : 0 ≤ T.burden W z := Finset.sum_nonneg fun i _ => T.total_nonneg (W.nonneg i) z
@[simp] theorem weigh_const (c : ℝ) : T.weigh W z (fun _ _ => c) = T.burden W z * c := by simp [weigh, burden, total_mul_const, Finset.sum_mul]
theorem weigh_const_mul (c : ℝ) : T.weigh W z (fun i ζ => c * f i ζ) = c * T.weigh W z f := by
  simp only [weigh, mul_left_comm _ c, total_const_mul, Finset.mul_sum]
theorem weigh_add (h : ∀ i, BddReal (f i)) (k : ∀ i, BddReal (g i)) : T.weigh W z (fun i ζ => f i ζ + g i ζ) = T.weigh W z f + T.weigh W z g := by
  simp only [weigh, mul_add, T.total_add ((W.confined _).mul (h _)) ((W.confined _).mul (k _)), Finset.sum_add_distrib]
@[fun_prop] theorem bddReal_weigh {α : Type*} [MeasurableSpace α] {z : α → Z} (h : ∀ i, BddReal (f i)) (k : Measurable z) :
    BddReal fun x => T.weigh W (z x) f := bddReal_sum fun i => T.bddReal_total ((W.confined i).mul (h i)) k
@[fun_prop] theorem bddReal_burden {α : Type*} [MeasurableSpace α] {z : α → Z} (k : Measurable z) : BddReal fun x => T.burden W (z x) :=
  bddReal_sum fun i => T.bddReal_total (W.confined i) k
theorem weigh_nonneg (l : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → 0 ≤ f i ζ) : 0 ≤ T.weigh W z f :=
  Finset.sum_nonneg fun i j => T.total_nonneg (fun ζ => by by_cases x : W.κ i ζ = 0; simp [x]; exact mul_nonneg (W.nonneg ..) (l i j ζ x)) z
theorem weigh_mono (h : ∀ i, BddReal (f i)) (k : ∀ i, BddReal (g i)) (l : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → f i ζ ≤ g i ζ) :
    T.weigh W z f ≤ T.weigh W z g := Finset.sum_le_sum fun i j => T.total_mono ((W.confined i).mul (h i)) ((W.confined i).mul (k i))
  (fun ζ => by by_cases x : W.κ i ζ = 0; simp [x]; exact mul_le_mul_of_nonneg_left (l i j ζ x) (W.nonneg ..)) z
theorem weigh_le (h : ∀ i, BddReal (f i)) (l : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → f i ζ ≤ B) : T.weigh W z f ≤ T.burden W z * B :=
  T.weigh_const W z B ▸ T.weigh_mono W z h (fun _ => .const B) l
theorem burden_eq_total : T.burden W z = T.total (∑ i ∈ W.index, W.κ i ·) z := (integral_finsetSum _ fun i _ => T.integrable_total (W.confined i) z).symm
theorem burden_le {ξ : ℝ} (p : 0 ≤ ξ) (l : ∀ ζ, ∑ i ∈ W.index, W.κ i ζ ≤ B) (s : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → |Z.pos ζ| ≤ ξ) :
    T.burden W z ≤ B * (8 * ξ + 4) :=
  T.burden_eq_total W z ▸ T.total_le (fun ζ => (abs_of_nonneg (Finset.sum_nonneg fun _ _ => W.nonneg ..)).trans_le (l ζ)) p
    (fun ζ n => (Finset.exists_ne_zero_of_sum_ne_zero n).elim fun i h => s i h.1 ζ h.2) z
end

section
variable {κ κ' : Z → ℝ} {m m' : Z → L.SubspaceFlag} {x y : L.SubspaceFlag} {B : ℝ}
theorem integrable_respond (k : Confined κ) (h : BddFlags m) (z : Z) (y : L.SubspaceFlag) {a : PrimePlace L → ℝ} (j : Measurable a := by fun_prop) :
    Integrable (fun ω => κ (T.θ ω * z⁻¹) * response ω.2 (a ω) (m (T.θ ω * z⁻¹)) y) (weights D) :=
  T.integrable_of_zero z k (by have := k.1; fun_prop) (by simp +contextual)
theorem respond_add (k : Confined κ) (k' : Confined κ') (h : BddFlags m) (t z y) :
    T.respond (fun ζ => κ ζ + κ' ζ) m t z y = T.respond κ m t z y + T.respond κ' m t z y := by
  simp only [respond, add_mul]; exact integral_add (T.integrable_respond k h z y) (T.integrable_respond k' h z y)
theorem respond_sub (k : Confined κ) (k' : Confined κ') (h : BddFlags m) (t z y) :
    T.respond (fun ζ => κ ζ - κ' ζ) m t z y = T.respond κ m t z y - T.respond κ' m t z y := by
  simp only [respond, sub_mul]; exact integral_sub (T.integrable_respond k h z y) (T.integrable_respond k' h z y)
theorem respond_sum {A : Type} (s : Finset A) {κ : A → Z → ℝ} (k : ∀ a, Confined (κ a)) (h : BddFlags m) (t z y) :
    T.respond (∑ a ∈ s, κ a ·) m t z y = ∑ a ∈ s, T.respond (κ a) m t z y := by
  simp only [respond, Finset.sum_mul]; exact integral_finsetSum _ fun a _ => T.integrable_respond (k a) h z y
theorem respond_four_abs (k : Confined κ) (h : BddFlags m) (h' : BddFlags m') (t z y y') :
    |T.respond κ m t z y - T.respond κ m' t z y - T.respond κ m t z y' + T.respond κ m' t z y'| ≤
      T.total (fun ζ => |κ ζ| * d2 (m ζ) (m' ζ)) z * d2 y y' := by
  have i {m} (h : BddFlags m) (y) := T.integrable_respond k h z y (a := fun ω => D.thick 1 (Z.pos z - t - log ω.1) ω)
  unfold respond total
  rw [← integral_sub' (i h y) (i h' y), ← integral_sub' ((i h y).sub (i h' y)) (i h y'), ← integral_add' (((i h y).sub (i h' y)).sub (i h y')) (i h' y'),
    ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((T.integrable_total (k.abs.mul (h.d2 h')) z).mul_const _) (.of_forall fun ω => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, ← mul_sub, ← mul_add, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((response_four_point ..).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp))) (by simp)
theorem respond_loads (k : Confined κ) (k' : Confined κ') (h : BddFlags m) (t z y y') :
    |T.respond κ m t z y - T.respond κ' m t z y - T.respond κ m t z y' + T.respond κ' m t z y'| ≤
      T.total (fun ζ => |κ ζ - κ' ζ| * ‖m ζ‖) z * d2 y y' := by
  convert T.respond_four_abs (k.sub k') h (.const 0) t z y y' using 2
  · simp only [T.respond_sub k k' h]; simp [respond]; ring
  · simp
theorem respond_const_mul (c : ℝ) (t z y) : T.respond (fun ζ => c * κ ζ) m t z y = c * T.respond κ m t z y := by
  simp only [respond, mul_assoc, integral_const_mul]
theorem respond_aut (τ : Aut L) (t z y) : T.respond κ (fun ζ => τ • m ζ) t z (τ • y) = T.respond κ m t z y := by simp only [respond, rampPairing_aut]
@[simp] theorem respond_zero_marks (t z y) : T.respond κ (fun _ => 0) t z y = 0 := by simp [respond]
@[simp] theorem respond_zero_loads (t z y) : T.respond (fun _ => 0) m t z y = 0 := by simp [respond]
@[simp] theorem respond_zero (t z) : T.respond κ m t z 0 = 0 := by simp [respond]
variable (k : Confined κ) (p : ∀ ζ, 0 ≤ κ ζ)
include k p
theorem le_respond (h : BddFlags m) (t z y) : T.total (fun ζ => κ ζ * pair (m ζ) y) z ≤ T.respond κ m t z y :=
  integral_mono (T.integrable_total (k.mul (h.pair (.const y))) z) (T.integrable_respond k h z y) fun _ => mul_le_mul_of_nonneg_left (pair_le_rampPairing ..) (p _)
theorem respond_four (h : BddFlags m) (h' : BddFlags m') (t z y y') :
    |T.respond κ m t z y - T.respond κ m' t z y - T.respond κ m t z y' + T.respond κ m' t z y'| ≤
      T.total (fun ζ => κ ζ * d2 (m ζ) (m' ζ)) z * d2 y y' := by simpa only [abs_of_nonneg (p _)] using T.respond_four_abs k h h' t z y y'
theorem abs_respond_sub_right (h : BddFlags m) (t z y y') :
    |T.respond κ m t z y - T.respond κ m t z y'| ≤ T.total (fun ζ => κ ζ * ‖m ζ‖) z * d2 y y' := by
  simpa using T.respond_four k p h (.const 0) t z y y'
theorem respond_mono_unit (h : BddFlags m) (z y) : Monotone fun t => T.respond κ m t z y := fun t t' l =>
  integral_mono_ae (T.integrable_respond k h z y) (T.integrable_respond k h z y) <| (ae_thick_pos D (Z.pos z - t')).mono fun ω ⟨_, o⟩ =>
    mul_le_mul_of_nonneg_left (rampPairing_anti _ _ _ o (by
      simp only [thick_eq, mul_assoc] at o ⊢; have := pos_of_mul_pos_right o (exp_nonneg _); gcongr)) (p _)
theorem respond_const_le (b : ∀ ζ, κ ζ ≤ B) (n : x.In (Neutral ·)) (f : y.height ≠ ∞) (t z) :
    T.respond κ (fun _ => x) t z y ≤ T.total κ z * pair x y + B * y.height.toReal / exp (Z.pos z - t) := by
  obtain rfl | q := ((p 1).trans (b 1)).eq_or_lt
  · simp [show κ = fun _ => 0 from funext fun ζ => (b ζ).antisymm (p ζ)]
  let W : Loads Z Unit := ⟨{()}, fun _ => κ, B, fun _ => k, fun _ => p, q, by simpa⟩
  have := ((mixedMarkingFamily T W t z).isAverage (.const x)).le f
  rw [← gain_eq T W t z fun _ => .const x, MarkedPlaceFamily.avg_const _ n, ← burden_eq, pair_smul_left _ _ (T.burden_nonneg ..)] at this
  simpa [gain, burden, W] using this
end

variable {m m' : ι → Z → L.SubspaceFlag} {x y R : L.SubspaceFlag} {S : Set Site} {ε : ℝ}

theorem mixed_translate (m : ι → Z → L.SubspaceFlag) (u : Z) (t z) :
    T.mixed (W.translate u) (fun i ζ => m i (ζ * u)) t z = T.mixed W m (t - Z.pos u) (u⁻¹ * z) := by
  unfold mixed gain respond; simp [mul_assoc, show -Z.pos u + Z.pos z - (t - Z.pos u) = Z.pos z - t by ring]

theorem gain_smul {c : ℝ} (p : 0 ≤ c) (t z y) : T.gain W m t z (c • y) = c * T.gain W m t z y := by
  simp [gain, respond, rampPairing_smul_right _ _ _ _ p, mul_left_comm _ c, integral_const_mul, p, mul_sub, Finset.mul_sum, mul_div_assoc]

theorem gain_smul_marks {c : ℝ} (p : 0 < c) (t z y) : T.gain W (fun i ζ => c • m i ζ) t z y = c * T.gain W m (t - log c) z y := by
  have e : exp (Z.pos z - (t - log c)) = c * exp (Z.pos z - t) := by rw [← sub_add, exp_add, exp_log p, mul_comm]
  simp only [gain, respond, mul_sub, Finset.mul_sum, ← integral_const_mul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => integral_congr_ae ((ae_thick_pos D (Z.pos z - t)).mono fun ω o => ?_)) (by rw [e]; field_simp)
  dsimp only; rw [rampPairing_smul_left _ _ _ o.2 p.le, mul_left_comm]; simp only [thick_eq, e, mul_assoc]

theorem mixed_congr (t z) (e : ∀ i ∈ W.index, ∀ᵐ ω ∂weights D, W.κ i (T.θ ω * z⁻¹) ≠ 0 → m i (T.θ ω * z⁻¹) = m' i (T.θ ω * z⁻¹)) :
    T.mixed W m t z = T.mixed W m' t z := by
  unfold mixed; congr 2; ext y
  exact congrArg (· - _) (Finset.sum_congr rfl fun i j => integral_congr_ae ((e i j).mono fun ω e => by by_cases x : W.κ i (T.θ ω * z⁻¹) = 0 <;> simp [x, e]))

variable (h : ∀ i, BddFlags (m i))
include h

variable (t : ℝ) (z : Z)

theorem isAverage : IsAverage (T.gain W m t z) (T.mixed W m t z) := by
  rw [gain_eq T W t z h, mixed_eq T W t z h]; exact MarkedPlaceFamily.isAverage _ (bddFlags_view T W z h)
theorem bdl_mixedMarking (τ) : Bdl (T.mixed W m t z τ) := by rw [mixed_eq T W t z h]; exact MarkedPlaceFamily.bundle_average _ (bddFlags_view T W z h) τ
theorem mean_mixed : (T.mixed W m t z).mean = T.weigh W z fun i ζ => (m i ζ).mean := by
  rw [mixed_eq T W t z h, weigh_eq T W t z fun i => (h i).mean, MarkedPlaceFamily.mean_eq _ (bddFlags_view T W z h)]
theorem gain_four (h' : ∀ i, BddFlags (m' i)) (y y') : |T.gain W m t z y - T.gain W m' t z y - T.gain W m t z y' + T.gain W m' t z y'| ≤
    (T.weigh W z fun i ζ => d2 (m i ζ) (m' i ζ)) * d2 y y' := by
  refine le_trans (le_of_eq ?_) ((Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ =>
    T.respond_four (W.confined i) (W.nonneg i) (h i) (h' i) t z y y').trans (Finset.sum_mul ..).ge))
  simp only [gain, Finset.sum_add_distrib, Finset.sum_sub_distrib]; congr 1; ring
theorem d2_mixed_le (h' : ∀ i, BddFlags (m' i)) : d2 (T.mixed W m t z) (T.mixed W m' t z) ≤ T.weigh W z fun i ζ => d2 (m i ζ) (m' i ζ) :=
  (T.isAverage W h t z).d2_le (T.isAverage W h' t z) (T.weigh_nonneg W z (by simp)) (le_of_abs_le (T.gain_four W h t z h' ..))
theorem d2_mixed_loads [DecidableEq ι] (W' : Loads Z ι) (s : W'.index ⊆ W.index) (e : W'.price = W.price) : d2 (T.mixed W m t z) (T.mixed W' m t z) ≤
    ∑ i ∈ W.index, T.total (fun ζ => |W.κ i ζ - if i ∈ W'.index then W'.κ i ζ else 0| * ‖m i ζ‖) z := by
  refine (T.isAverage W h t z).d2_le (T.isAverage W' h t z) (Finset.sum_nonneg fun _ _ => T.total_nonneg (fun _ => mul_nonneg (by simp) (by simp)) z) ?_
  have k (i) : Confined fun ζ => if i ∈ W'.index then W'.κ i ζ else 0 := by split_ifs <;> fun_prop
  have j (y) : ∑ i ∈ W'.index, T.respond (W'.κ i) (m i) t z y = ∑ i ∈ W.index, T.respond (fun ζ => if i ∈ W'.index then W'.κ i ζ else 0) (m i) t z y :=
    Finset.sum_subset_zero_on_sdiff s (by simp +contextual) (by simp +contextual)
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun i _ => le_of_abs_le (T.respond_loads (W.confined i) (k i) (h i) t z ..)).trans (Finset.sum_mul ..).ge)
  simp only [gain, j, e, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
theorem norm_mixed_le : ‖T.mixed W m t z‖ ≤ T.weigh W z (‖m · ·‖) := by
  rw [mixed_eq T W t z h, weigh_eq T W t z fun i => (h i).norm]; exact MarkedPlaceFamily.norm_le _ (bddFlags_view T W z h)
theorem height_mixed_le : (T.mixed W m t z).height.toReal ≤ exp (Z.pos z - t) / W.price * T.weigh W z (‖m · ·‖) ^ 2 / 4 := by
  rw [mixed_eq T W t z h, weigh_eq T W t z fun i => (h i).norm]; exact MarkedPlaceFamily.height_le _ (bddFlags_view T W z h)
theorem lawSupportedIn_mixed {a b : ℝ} (l : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → (m i ζ).LawSupportedIn (Icc a b)) :
    (T.mixed W m t z).LawSupportedIn (Icc (T.burden W z * a) (T.burden W z * b)) := by
  rw [mixed_eq T W t z h, burden_eq T W t]
  exact MarkedPlaceFamily.lawSupportedIn_avg _ (bddFlags_view T W z h) (ae_tagged (κ := fun i ω => W.κ i (T.θ ω * z⁻¹)) (by fun_prop) fun i => .of_forall fun _ => l _ i.mem _)
theorem momentLE_mixed {B : ℝ} (l : ∀ i ζ, (m i ζ).MomentLE B) : (T.mixed W m t z).MomentLE (T.burden W z ^ 4 * B) := by
  rw [mixed_eq T W t z h, burden_eq T W t]; exact MarkedPlaceFamily.momentLE _ (bddFlags_view T W z h) fun _ => l ..
theorem mixed_aut (τ : Aut L) : T.mixed W (fun i ζ => τ • m i ζ) t z = τ • T.mixed W m t z := by
  rw [mixed_eq T W t z h, mixed_eq T W t z fun i => (h i).aut τ, MarkedPlaceFamily.aut_eq _ (bddFlags_view T W z h)]
theorem mixed_perm (g) : T.mixed W (fun i ζ => (m i ζ).map (.ofEmb (perm g))) t z = (T.mixed W m t z).map (.ofEmb (perm g)) := by
  have e := Map.isEmb_ofEmb (ι := Unit) (perm (L := L) g)
  rw [mixed_eq T W t z h, mixed_eq T W t z fun i => .of_le ((h i).1.map e.d2_le) (fun _ => (e.norm _).le) (h i).norm, MarkedPlaceFamily.perm_eq _ (bddFlags_view T W z h)]
theorem mixed_smul {c : ℝ} (p : 0 < c) : T.mixed W (fun i ζ => c • m i ζ) t z = c • T.mixed W m (t - log c) z :=
  (T.isAverage W (fun i => (h i).smul (.const c)) t z).unique ((T.isAverage W h _ z).smul p.le (T.gain_smul W p.le ..)) fun y _ => T.gain_smul_marks W p t z y
theorem on_mixed (o : ∀ i ∈ W.index, ∀ ζ, (m i ζ).In (On S ·)) : (T.mixed W m t z).In (On S ·) := by
  rw [mixed_eq T W t z h]; exact MarkedPlaceFamily.on_of _ (bddFlags_view T W z h) fun x => o _ x.1.mem _
theorem le_pair_mixed (n : x.In (Neutral ·)) : (T.weigh W z fun i ζ => pair (m i ζ) x) ≤ pair (T.mixed W m t z) x := by
  rw [mixed_eq T W t z h, weigh_eq T W t z fun i => (h i).pair (.const x)]; exact MarkedPlaceFamily.le_pair _ (bddFlags_view T W z h) n
theorem mixed_flat {C} (c : IsFlatCone C) (k : ∀ i ζ, m i ζ ∈ C) (j : y ∈ C) (e : ∀ x ∈ C, pair y x = T.weigh W z fun i ζ => pair (m i ζ) x) :
    T.mixed W m t z = y := by
  rw [mixed_eq T W t z h]
  exact MarkedPlaceFamily.flat _ (bddFlags_view T W z h) c (fun _ => k ..) j fun x l => (e x l).trans (weigh_eq T W t z fun i => (h i).pair (.const x))
theorem d2_mixed_add_smul_sq (r : R.In (Neutral ·)) {c : ι → Z → ℝ} (k : ∀ i, BddReal (c i)) (p : ∀ i ζ, 0 ≤ c i ζ) :
    d2 (T.mixed W (fun i ζ => m i ζ + c i ζ • R) t z) (T.mixed W m t z + T.weigh W z c • R) ^ 2 ≤
      2 * T.weigh W z c * (pair (T.mixed W m t z) R - T.weigh W z fun i ζ => pair (m i ζ) R) := by
  rw [mixed_eq T W t z h, mixed_eq T W t z fun i => (h i).add ((BddFlags.const R).smul (k i)), weigh_eq T W t z fun i => (h i).pair (.const R)]
  exact MarkedPlaceFamily.d2_add_smul_sq _ (bddFlags_view T W z h) r (bddReal_view T W z k) (fun _ => p ..) (weigh_eq T W t z k).symm
theorem d2_mixed_add_sq (r : R.In (Neutral ·)) : d2 (T.mixed W (m · · + R) t z) (T.mixed W m t z + T.burden W z • R) ^ 2 ≤
    2 * T.burden W z * (pair (T.mixed W m t z) R - T.weigh W z fun i ζ => pair (m i ζ) R) := by
  simpa using T.d2_mixed_add_smul_sq W h t z r (fun _ => .const 1) (by simp)
theorem mixed_add_apart (r : R.In (Neutral ·)) (o : ∀ i ∈ W.index, ∀ ζ, (m i ζ).In (On S ·)) (o' : R.In (On Sᶜ ·)) :
    T.mixed W (m · · + R) t z = T.mixed W m t z + T.burden W z • R := by
  rw [mixed_eq T W t z h, mixed_eq T W t z fun i => (h i).add (.const R), burden_eq T W t]
  exact MarkedPlaceFamily.add_apart _ (bddFlags_view T W z h) r (fun x => o _ x.1.mem _) o'
theorem gain_le_given (h' : ∀ i, BddFlags (m' i)) (n : ∀ i ζ, (m i ζ).In (Neutral ·)) (r : R.In (Neutral ·))
    (o : ∀ i ∈ W.index, ∀ ζ, (m' i ζ).In (On S ·)) (o' : R.In (On Sᶜ ·)) (f : y.height ≠ ∞) :
    T.gain W m t z y ≤ (‖T.mixed W m' t z‖ + T.weigh W z fun i ζ => d2 (m i ζ + R) (m' i ζ + R)) * ‖y‖ := by
  rw [gain_eq T W t z h, mixed_eq T W t z h', weigh_eq T W t z fun i => ((h i).add (.const R)).d2 ((h' i).add (.const R))]
  exact MarkedPlaceFamily.gain_le_of_add _ (bddFlags_view T W z h) (bddFlags_view T W z h') (fun _ => n _ _) r
    (MarkedPlaceFamily.add_apart _ (bddFlags_view T W z h') r (fun x => o _ x.1.mem _) o') f
theorem norm_le_given (h' : ∀ i, BddFlags (m' i)) (n : ∀ i ζ, (m i ζ).In (Neutral ·)) (r : R.In (Neutral ·))
    (o : ∀ i ∈ W.index, ∀ ζ, (m' i ζ).In (On S ·)) (o' : R.In (On Sᶜ ·)) :
    ‖T.mixed W m t z‖ ≤ ‖T.mixed W m' t z‖ + T.weigh W z fun i ζ => d2 (m i ζ + R) (m' i ζ + R) :=
  (T.isAverage W h t z).norm_le (add_nonneg (by simp) (T.weigh_nonneg W z (by simp))) (T.gain_le_given W h t z h' n r o o' (T.isAverage W h t z).finite)
theorem d2_le_given (h' : ∀ i, BddFlags (m' i)) (r : R.In (Neutral ·)) (o : ∀ i ∈ W.index, ∀ ζ, (m' i ζ).In (On S ·)) (o' : R.In (On Sᶜ ·)) :
    d2 (T.mixed W m t z + T.burden W z • R) (T.mixed W m' t z + T.burden W z • R) ≤
      √(2 * T.burden W z * (pair (T.mixed W m t z) R - T.weigh W z fun i ζ => pair (m i ζ) R)) +
        T.weigh W z fun i ζ => d2 (m i ζ + R) (m' i ζ + R) := by
  rw [← T.mixed_add_apart W h' t z r o o']
  exact (d2_triangle ..).trans (add_le_add ((d2_comm ..).trans_le (le_sqrt_of_sq_le (T.d2_mixed_add_sq W h t z r)))
    (T.d2_mixed_le W (fun i => (h i).add (.const R)) t z fun i => (h' i).add (.const R)))
private theorem unmarked_load {p} {Δ : ℝ} (r : R.In (Neutral ·)) (u : ∀ i ∈ W.index, ∀ ζ, Z.pos ζ + Z.pos z = log (p : Nat.Primes) → W.κ i ζ = 0)
    (d : 0 < Δ) (e : 0 < ε) : ∫ v, response v (Δ * D.ord p v) (T.mixed W m t z) R ∂placesOver D p ≤ pair (T.mixed W m t z) R +
      √(2 * ε * (pair (T.mixed W m t z) R - T.weigh W z fun i ζ => pair (m i ζ) R)) / ε * ‖T.mixed W m t z‖ +
        ε * (exp (Z.pos z - t) / W.price) / Δ / 2 * ‖R‖ ^ 2 := by
  have q := W.price_pos
  have w := Integers.weight_pos p
  have := Integers.log_prime_pos p; have := Integers.prime_pos p
  let κ := {ζ | Z.pos ζ + Z.pos z = log p}.indicator fun _ => W.price
  have k : Confined κ := ⟨(BddReal.const _).indicator (measurableSet_eq_fun (by fun_prop) (by fun_prop)), |log p - Z.pos z|,
    fun ζ n => by have := mem_of_indicator_ne_zero n; rw [eq_sub_of_add_eq this]⟩
  have one (f : PrimePlace L → ℝ) : ∫ ω, κ (T.θ ω * z⁻¹) * f ω ∂weights D = log p / p * W.price * ∫ v, f (p, v) ∂placesOver D p := by
    rw [integral_weights_single D p fun ω n => mul_eq_zero_of_left (indicator_of_notMem (fun x => n (Subtype.ext (Nat.cast_injective
      (log_injOn_pos (Integers.prime_pos _) (Integers.prime_pos _) (by simpa [T.pos_θ] using x))))) _) _]
    simp [T.pos_θ, integral_const_mul, mul_assoc]
  let V : Loads Z (Option ι) := ⟨W.index.insertNone, fun i => i.elim κ W.κ, W.price, Option.rec k W.confined,
    Option.rec (indicator_nonneg fun _ _ => q.le) W.nonneg, q, fun ζ => by
      by_cases x : Z.pos ζ + Z.pos z = log p <;> simp +contextual [κ, x, u, W.leStrengthBoundPrice]⟩
  let m' (i : Option ι) := i.elim (fun _ => 0) m
  let c (i : Option ι) (_ : Z) := i.elim (ε / (log p / p * W.price)) fun _ => 0
  have h' : ∀ i, BddFlags (m' i) := Option.rec (.const 0) h
  have same : T.mixed V m' t z = T.mixed W m t z := (T.isAverage V h' t z).unique (T.isAverage W h t z) (by simp [gain, V, m'])
  have a := le_sqrt_of_sq_le (T.d2_mixed_add_smul_sq V h' t z r (c := c) (fun _ => .const _) (by rintro (_ | _) _ <;> dsimp [c] <;> positivity))
  rw [same, show T.weigh V z c = ε by simp [weigh, V, c, total, one]; field_simp,
    show (T.weigh V z fun i ζ => pair (m' i ζ) R) = T.weigh W z fun i ζ => pair (m i ζ) R by simp [weigh, V, m']] at a
  have b := (T.isAverage V (m := fun i ζ => m' i ζ + c i ζ • R) (fun i => (h' i).add (.const (c i 1 • R))) t z).le (T.isAverage W h t z).finite
  have g (y) : T.gain V (fun i ζ => m' i ζ + c i ζ • R) t z y =
      ε * (∫ v, response v (exp (Z.pos z - t) / W.price * ε * D.ord p v) R y ∂placesOver D p) + T.gain W m t z y := by
    simp [gain, V, m', c, add_sub_assoc]
    rw [respond, one, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ((ae_ord_pos D p).mono fun v o => ?_)
    dsimp only
    rw [thick_eq D _ (p, v), rampPairing_smul_left _ _ _ (by positivity) (by positivity), ← mul_assoc]
    congr 1 <;> [skip; congr 1] <;> field_simp
  rw [g, (T.isAverage W h t z).eq] at b
  generalize T.mixed V (fun i ζ => _ + _) t z = Y' at a b
  generalize T.mixed W m t z = Y at a b ⊢
  have s : 0 < exp (Z.pos z - t) / W.price := by positivity
  generalize exp (Z.pos z - t) / W.price = σ at b s ⊢
  have c := (le_of_abs_le (abs_pair_sub_le Y' (Y + ε • R) Y)).trans (mul_le_mul_of_nonneg_right a Y.norm_nonneg)
  rw [pair_add_self, pair_smul_right _ _ e.le] at c
  have j (c : ℝ) (y z : L.SubspaceFlag) : Integrable (fun v => response v (c * D.ord p v) y z) (placesOver D p) := BddReal.integrable (by fun_prop)
  have x := integral_mono_ae (j Δ Y R) ((j (σ * ε) R Y).add (integrable_const (ε * σ / Δ / 2 * ‖R‖ ^ 2))) <| (ae_ord_pos D p).mono fun v q =>
    (rampPairing_exchange v Y R (mul_pos d q) (div_pos (mul_pos e s) d)).trans_eq (by simp only [Pi.add_apply]; congr 2; field_simp)
  rw [integral_add' (j ..) (integrable_const _), integral_const] at x
  refine x.trans (add_le_add (le_of_mul_le_mul_left ?_ e) (by simp))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ e.ne']; linarith
theorem mixed_unmarked {p} {Δ η : ℝ} (r : R.In (Neutral ·)) (u : ∀ i ∈ W.index, ∀ ζ, Z.pos ζ + Z.pos z = log (p : Nat.Primes) → W.κ i ζ = 0) (d : 0 < Δ)
    (l : pair (T.mixed W m t z) R ≤ η) (l' : pair (T.mixed W m t z) R ≤ η + T.weigh W z fun i ζ => pair (m i ζ) R) :
    ∫ v, response v (Δ * D.ord p v) (T.mixed W m t z) R ∂placesOver D p ≤
      η + 2 * √(√η) * ‖T.mixed W m t z‖ + √η * ‖R‖ ^ 2 * (exp (Z.pos z - t) / W.price / Δ) := by
  have c : Continuous fun η => η + 2 * √(√η) * ‖T.mixed W m t z‖ + √η * ‖R‖ ^ 2 * (exp (Z.pos z - t) / W.price / Δ) := by fun_prop
  refine ge_of_tendsto (c.continuousWithinAt (s := Ioi η)) (eventually_nhdsWithin_of_forall fun s (k : η < s) => ?_)
  have q : 0 < s := by linarith [T.le_pair_mixed W h t z r]
  refine (unmarked_load T W h t z r u d (sqrt_pos.2 q)).trans (add_le_add (add_le_add (l.trans k.le) (mul_le_mul_of_nonneg_right ?_ (by simp))) ?_)
  · rw [div_le_iff₀ (by positivity), sqrt_le_left (by positivity), mul_pow, mul_pow, sq_sqrt q.le, sq_sqrt (by positivity)]
    nlinarith [sqrt_pos.2 q]
  · have : 0 ≤ √s * ‖R‖ ^ 2 * (exp (Z.pos z - t) / W.price / Δ) := by have := W.price_pos; positivity
    exact le_of_eq_of_le (by ring) (half_le_self this)
theorem gain_le_bessel {A : Type} [Fintype A] [DecidableEq A] {j : ι → Z → A} {ϱ} {x : A → L.SubspaceFlag} (n : ∀ i ζ, (m i ζ).In (Neutral ·)) (o : IsOrthogonalStaircase ϱ x)
    (u : ∀ i a, MeasurableSet {ζ | j i ζ = a}) (f : y.height ≠ ∞) : T.gain W m t z y ≤
      (√(∑ a, (T.weigh W z fun i ζ => if j i ζ = a then 1 else 0) ^ 2) + T.weigh W z fun i ζ => d2 (m i ζ + ϱ) (x (j i ζ) + ϱ)) * ‖y‖ := by
  let : MeasurableSpace A := ⊤
  have J (i) : Measurable (j i) := measurable_to_countable' (u i)
  have b (a i) : BddReal fun ζ => if j i ζ = a then 1 else 0 := BddReal.comp (f := fun b => if b = a then 1 else 0) ⟨.of_discrete, 1, by grind⟩ (J i)
  have U (a) : MeasurableSet {x : Tag W.index × PrimePlace L | j x.1.val (T.θ x.2 * z⁻¹) = a} := by
    simpa using measurableSet_eq_fun (bddReal_view T W z (b a)).1 (measurable_const (a := 1))
  rw [gain_eq T W t z h, weigh_eq T W t z fun i => ((h i).add (.const ϱ)).d2 (((BddFlags.of_finite x).comp (J i)).add (.const ϱ))]
  simpa only [weigh_eq T W t z (b _), ← integral_indicator_one (U _), indicator_apply, mem_ofPred_eq, Pi.one_apply] using
    (mixedMarkingFamily T W t z).bessel (bddFlags_view T W z h) (fun _ => n _ _) o U f

omit h in
theorem mixed_eq_avg {i} {U : Set Z} (h : BddFlags (m i)) (s : W.index = {i}) (e : W.κ i = U.indicator fun _ => W.price) :
    T.mixed W m t z = W.price • T.avg (U.indicator (m i)) t z := by
  have q := W.price_pos
  have k : Marked (U.indicator (m i)) := by
    convert ((W.confined i).mul (.const W.price⁻¹)).marked h with ζ
    by_cases x : ζ ∈ U <;> simp [e, x, q.ne']
  have a : IsAverage (fun y => T.resp (U.indicator (m i)) t z y - y.height.toReal / exp (Z.pos z - t)) (T.avg (U.indicator (m i)) t z) :=
    ⟨T.height_avg_ne_top k t z, fun f => sub_le_iff_le_add.2 (T.resp_le k t z f), by simp [T.resp_avg k]⟩
  have g : T.gain W m t z = fun y => W.price * (T.resp (U.indicator (m i)) t z y - y.height.toReal / exp (Z.pos z - t)) := by
    ext y; simp only [gain, s, Finset.sum_singleton, mul_sub, mul_div_assoc, respond, resp, ← integral_const_mul, e]
    congr with ω; by_cases x : T.θ ω * z⁻¹ ∈ U <;> simp [x]
  have b := a.smul q.le (mul_left_cancel₀ q.ne' (by simpa only [g] using T.gain_smul W (m := m) q.le t z _))
  unfold mixed; rw [g]; exact (Classical.epsilon_spec ⟨_, b⟩).unique b fun _ _ => rfl

theorem d2_mixed_unit (t' : ℝ) : d2 (T.mixed W m t z) (T.mixed W m t' z) ≤ 2 * |t - t'| * T.weigh W z (‖m · ·‖) := by
  wlog l : t' ≤ t generalizing t t'
  · rw [d2_comm, abs_sub_comm]; exact this _ _ (by linarith)
  have e (y : L.SubspaceFlag) : d2 (exp (t' - t) • y) y ≤ |t - t'| * ‖y‖ := by
    nth_rw 2 [← Flag.one_smul y]
    rw [d2_smul_smul _ (exp_nonneg _) zero_le_one, abs_of_nonpos (by simpa), abs_of_nonneg (by simpa)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (t' - t)]) (by simp)
  have k (i) := (h i).smul (.const (exp (t' - t)))
  have a := (T.d2_mixed_le W k t' z h).trans (T.weigh_mono W z (fun i => (k i).d2 (h i)) (fun i => (BddReal.const _).mul (h i).norm) fun _ _ _ _ => e _)
  rw [T.mixed_smul W h _ _ (exp_pos _), log_exp, sub_sub_cancel, T.weigh_const_mul] at a
  grw [d2_triangle _ (exp (t' - t) • T.mixed W m t z), a, d2_comm, e, T.norm_mixed_le W h]; linarith

theorem d2_mixed_move {B : ℝ} (b : ∀ i ∈ W.index, ∀ ζ, ‖m i ζ‖ ≤ B) (u : Z) : d2 (T.mixed W m t z) (T.mixed W m (t - Z.pos u) (u⁻¹ * z)) ≤
    ∑ i ∈ W.index, T.total (fun ζ => 2 * B * |W.κ i ζ - W.κ i (ζ * u)| + d2 (W.κ i ζ • m i ζ) (W.κ i (ζ * u) • m i (ζ * u))) z := by
  classical
  have h' (i) := (h i).comp (measurable_mul_const u)
  grw [← mixed_translate, d2_triangle _ (T.mixed (W.translate u) m t z), T.d2_mixed_loads W h t z (W.translate u) subset_rfl rfl, T.d2_mixed_le _ h t z h']
  refine Finset.sum_add_distrib.ge.trans (Finset.sum_le_sum fun i j => ?_)
  have k : Confined fun ζ => W.κ i (ζ * u) := (W.translate u).confined i
  have a := ((W.confined i).sub k).abs
  simp only [Loads.translate_index, j, ite_true, Loads.translate_κ]
  rw [← T.total_add (a.mul (h i).norm) (k.mul ((h i).d2 (h' i)))]
  refine T.total_mono ((a.mul (h i).norm).add (k.mul ((h i).d2 (h' i)))) ((a.mul_left (.const _)).add (((W.confined i).marked (h i)).d2 (k.marked (h' i)))) (fun ζ => ?_) z
  grw [← d2_smul _ _ (W.nonneg ..), d2_triangle _ (W.κ i ζ • m i ζ), d2_smul_smul _ (W.nonneg ..) (W.nonneg ..), abs_sub_comm, b i j]; linarith

theorem exists_norm_le : ∃ B ≥ 0, ∀ i ∈ W.index, ∀ ζ, ‖m i ζ‖ ≤ B :=
  (Tag.bddFlags (s := W.index) h).bounded.elim fun B b => ⟨max B 0, by simp, fun i j ζ => le_max_of_le_left (b (⟨i, j⟩, ζ))⟩

private theorem sqMeasurable_scale (s : ℝ) : SqMeasurable fun z => T.mixed W m (Z.pos z - s) z := by
  obtain ⟨B, p, b⟩ := exists_norm_le W h
  let n : ℝ := 2 * W.index.card
  have q : 0 ≤ n := by positivity
  let f (ζ) (i : Tag W.index) := (n * (2 * B) * W.κ i.val ζ, Sq.mk (n • W.κ i.val ζ • m i.val ζ))
  have k (i) := (W.confined i).marked (h i)
  have F : StronglyMeasurable f := stronglyMeasurable_pi fun i => (Measurable.stronglyMeasurable (by fun_prop)).prodMk ((k _).smul (.const n)).measurable
  let o (_ : Tag W.index) := ((0 : ℝ), Sq.mk (0 : L.SubspaceFlag))
  have I (z : Z) : Integrable (fun ω => dist (f (T.θ ω * z⁻¹)) o) (weights D) := by
    have j (i) := T.integrable_total (((W.confined i).mul_left (.const (n * (2 * B)))).abs.add ((k i).smul (.const n)).norm) z
    refine (integrable_finsetSum W.index fun i _ => j i).mono' ((F.comp_measurable (by fun_prop)).dist stronglyMeasurable_const).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg dist_nonneg, dist_pi_le_iff (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (Flag.norm_nonneg _))]
    exact fun i => le_trans (by simp [f, o, Prod.dist_eq, -abs_mul, -norm_mul]) (Finset.single_le_sum (fun _ _ => add_nonneg (abs_nonneg _) (Flag.norm_nonneg _)) i.mem)
  have G (z : Z) := F.comp_measurable (measurable_mul_const z⁻¹)
  refine Averages.stronglyMeasurable_of_integral ((weights D).map T.θ) (F.comp_measurable (g := fun x : Z × Z => x.2 * x.1⁻¹) (by fun_prop)) o
    (fun z => (integrable_map_measure ((G z).dist stronglyMeasurable_const).aestronglyMeasurable T.measurable_θ.aemeasurable).2 (I z)) fun z z' => ?_
  have a := T.d2_mixed_move W h (Z.pos z - s) z b (z * z'⁻¹)
  rw [show Z.pos z - s - Z.pos (z * z'⁻¹) = Z.pos z' - s by simp; ring, show (z * z'⁻¹)⁻¹ * z = z' by simp] at a
  refine a.trans (le_trans ?_ (integral_map T.measurable_θ.aemeasurable ((G z).dist (G z')).aestronglyMeasurable).ge)
  obtain e | e := W.index.eq_empty_or_nonempty
  · simp only [e, Finset.sum_empty]; positivity
  have c : (0 : ℝ) < W.index.card := by simpa
  have J : Integrable (fun ω => dist (f (T.θ ω * z⁻¹)) (f (T.θ ω * z'⁻¹))) (weights D) := ((I z).add (I z')).mono'
    (((G z).dist (G z')).comp_measurable T.measurable_θ).aestronglyMeasurable (.of_forall fun _ => by simpa using dist_triangle_right ..)
  refine (Finset.sum_le_card_nsmul _ _ _ fun i j => integral_mono_of_nonneg (.of_forall fun _ => add_nonneg (by positivity) (d2_nonneg ..))
    (J.div_const W.index.card) (.of_forall fun ω => ?_)).trans (by simp [integral_div, mul_div_cancel₀ _ c.ne'])
  have := dist_le_pi_dist (f (T.θ ω * z⁻¹)) (f (T.θ ω * z'⁻¹)) ⟨i, j⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Sq.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), d2_smul _ _ q] at this
  simp only [le_div_iff₀ c, mul_assoc (T.θ ω), inv_mul_cancel_left]; linarith [this.1, this.2]

@[fun_prop] theorem sqMeasurable_mixed {α : Type*} [MeasurableSpace α] {t : α → ℝ} {z : α → Z} (a : Measurable t) (b : Measurable z) :
    SqMeasurable fun x => T.mixed W m (t x) (z x) := by
  have c (z) : Continuous fun t => Sq.mk (T.mixed W m t z) :=
    (LipschitzWith.of_dist_le' fun t t' => (T.d2_mixed_unit W h t z t').trans_eq (mul_right_comm ..)).continuous
  simpa [Function.comp_def, SqMeasurable] using (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun s z => Sq.mk (T.mixed W m (Z.pos z - s) z))
    (fun z => (c z).comp (by fun_prop)) (sqMeasurable_scale T W h)).comp_measurable (g := fun x => (Z.pos (z x) - t x, z x)) (by fun_prop)

@[fun_prop] theorem bddFlags_mixed {α : Type*} [MeasurableSpace α] {t : α → ℝ} {z : α → Z} (a : Measurable t) (b : Measurable z) :
    BddFlags fun x => T.mixed W m (t x) (z x) :=
  .of_le (T.sqMeasurable_mixed W h a b) (fun _ => T.norm_mixed_le W h ..) (T.bddReal_weigh W (fun i => (h i).norm) b)

end GaussianFoundations.SlidingFunctions.Frobenius
