import Gln.GaussianModel.FiniteCovers.Cells.Energy
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules MeasureTheory Set Filter Cells
open GaussianFoundations.Integers (placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : ℂˣ →ₜ* Z} {C : Motives.Curve D Z} [C.Sharp]

namespace Cells

theorem weil {φ α : Z → ℝ} (o : IsOpenProfile φ) (o' : IsOpenProfile α) (c : Continuous φ) (c' : Continuous α) (e : C.energy φ ≠ ∞) (e' : C.energy α ≠ ∞)
    (d : φ ⊓ α = 0) {s : Finset Nat.Primes} (good : ∀ p ∈ s, p ∈ C.good)
    (once : ∀ p ∈ s, ∀ v, ∀ k ≠ (1 : ℤ), ∀ z ∈ tsupport φ, z * C.frob (p, v) ^ k ∉ tsupport α) {f : Nat.Primes → L.Place → ℝ}
    (int : ∀ p, Integrable (f p) (placesOver D p)) (le : ∀ p ∈ s, ∀ v, f p v ≤ Real.log p * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v))) :
    ∑ p ∈ s, ∫ v, f p v ∂placesOver D p ≤ mass φ * comass α + mass α * comass φ + (C.energy φ).toReal + (C.energy α).toReal := by
  obtain ⟨w, m⟩ := exists_nat_gt (mass (φ ⊔ α))
  obtain ⟨m₁, m₂⟩ := SlidingFunctions.Curves.masses o o' m
  have w0 := (mass_nonneg o.profile).trans_lt m₁
  have μ := mass_sup_add_inf o.profile o'.profile
  have ν := comass_sup_add_inf o.profile o'.profile
  simp only [d, mass_zero, comass_zero, add_zero] at μ ν
  have x := (C.bdl_K o m₁).2 e
  have y := (C.bdl_K o' m₂).2 e'
  have top : rk (C.K w φ ⊔ C.K w α) = 1 := by
    have := rk_sup_add_inf (C.K w φ) (C.K w α)
    rw [← C.K_sup o o' m, C.rk_K o m₁, C.rk_K o' m₂, C.rk_K (o.sup o') m, μ] at this
    linear_combination this
  obtain ⟨δ, i, -, sum, loss⟩ := (cost_lengthBound_sup x y).exists_loss D
  calc _ ≤ ∑ p ∈ s, ∫ v, w * δ p v ∂placesOver D p := by
        refine Finset.sum_le_sum fun p k => integral_mono_ae (int p) ((i p).const_mul _) ?_
        filter_upwards [loss p, C.sharp (good p k), ae_liesOver D p] with v loss h lies
        have q := h.ord_pos
        obtain ⟨a, len, a0⟩ := ((h.eventually_length o o' m c c' (once p k v)).and (eventually_gt_atTop 0)).exists
        grw [le p k v, ← loss (a / D.ord p v) (by positivity), div_mul_cancel₀ _ q.ne', top]
        simp only [SlidingFunctions.Curves.excTo_eq_locDist _ _ _ a0.le, lies.regular.locDist_eq a0, dist_eq_two_mul_excess, exc, Spec.rk_eq, C.rk_K o' m₂] at len
        field_simp at len ⊢
        linarith
    _ ≤ _ := by
      simp only [integral_const_mul]
      grw [← Finset.mul_sum, sum, ← C.K_sup o o' m]
      have := C.ht_K (o.sup o') m ((C.bdl_K (o.sup o') m).1 (C.K_sup o o' m ▸ Class.inf _ x y))
      rw [μ, ν] at this
      linarith [C.ht_K o m₁ e, C.ht_K o' m₂ e', (C.energy (φ ⊔ α)).toReal_nonneg, mul_nonneg w0.le (Degrees.ht_nonneg (Class.sup _ x y))]

theorem abs_exp_sub_le {x y : ℝ} (a : x ≤ 0) (b : y ≤ 0) : |Real.exp x - Real.exp y| ≤ |x - y| := by
  simpa using (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (C := 1) (by simp) (by simp) b a

theorem mass_le {α : Z → ℝ} {a b h : ℝ} (n : 0 ≤ α) (l : α ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc a b)) (k : a ≤ b) : mass α ≤ (b - a) * h := by
  have m := Z.measurable_pos (measurableSet_Icc (a := a) (b := b))
  refine (integral_mono_of_nonneg (.of_forall n) ((integrable_indicator_iff m).2 (integrableOn_const (Z.isCompact_setOf_pos_mem_Icc a b).measure_ne_top)) (.of_forall l)).trans ?_
  rw [integral_indicator_const _ m]; simp [measureReal_def, Z.volume_preimage_pos, k]

theorem abs_le_of_lipschitz {g : Z → ℝ} {b Q : ℝ} (n : 0 ≤ b) (q : 0 ≤ Q) (s : ∀ z, g z ≠ 0 → |Z.pos z| ≤ b) (lip : ∀ x y, |g x - g y| ≤ Q * dist x y) (z) :
    |g z| ≤ Q * (2 * b + 1) := by
  by_cases e : g z = 0
  · rw [e, abs_zero]; positivity
  have : g (z * Z.real (2 * b + 1)) = 0 := by_contra fun k => by
    have := (abs_le.1 (s _ k)).2
    rw [Z.pos_mul, Z.pos_real] at this
    linarith [(abs_le.1 (s _ e)).1]
  simpa [this, abs_of_nonneg (show 0 ≤ 2 * b + 1 by positivity)] using lip (z * Z.real (2 * b + 1)) z

end Cells

namespace HasNoDiffusionPart
variable [Linear Z]

theorem quadraticPart_le_of_lipschitz {E : (Z → ℝ) → ℝ≥0∞} (H : HasNoDiffusionPart E ι) {b : ℝ} (p : 0 < b) : ∃ K > 0, ∀ (α : Z → ℝ) (h ξ N : ℝ), 0 < h → 1 ≤ N → 0 ≤ α →
    α ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc (ξ - b) (ξ + b)) → (∀ x y, |α x - α y| ≤ h * N * dist x y) → E α ≤ .ofReal (K * h ^ 2 * Real.exp ξ * N) := by
  obtain ⟨K, k, le⟩ := H.lipschitz_le b
  refine ⟨4 * K * b, by positivity, fun α h ξ N q n z l lip => ?_⟩
  grw [le α h ξ (2 * b) N q (by linarith) z l ((measureReal_mono (support_subset z l) (Z.isCompact_setOf_pos_mem_Icc _ _).measure_ne_top).trans
    (by simp [measureReal_def, Z.volume_preimage_pos, ← two_mul, p.le])) lip,
    show Real.log (2 + N) ≤ 2 * N by linarith [Real.log_le_sub_one_of_pos (show 0 < 2 + N by linarith)]]
  exact le_of_eq (congrArg _ (by ring))

variable (H : HasNoDiffusionPart C.energy ι)
include H

theorem sum_log_div_mul_integral_le_mass_add : ∃ n : ℕ, ∀ b > 0, ∃ K : ℝ, ∀ (F : Z → ℝ) (r : ℝ), r ∈ Ioc 0 2⁻¹ → 0 ≤ F → F ≤ constIndicatorProfile 1 (Z.pos ⁻¹' Icc (-b) b) →
    (∀ x y, |F x - F y| ≤ r⁻¹ * dist x y) → ∀ (z : Z) (s : Finset Nat.Primes) (f : Nat.Primes → L.Place → ℝ), 3 * b + 1 < Z.pos z →
      (∀ p ∈ s, p ∈ C.good ∧ Z.pos z - b ≤ Real.log p) → (∀ p, Integrable (f p) (placesOver D p)) →
        (∀ p ∈ s, ∀ v x, dist x 1 < 2 * r → f p v ≤ F (x * (C.frob (p, v) * z⁻¹))) →
          ∑ p ∈ s, Real.log p / p * ∫ v, f p v ∂placesOver D p ≤ mass F + K / (Real.exp (Z.pos z / 2) * r ^ (n + 2)) := by
  refine (Linear.le_volume_ball Z).imp fun n ball b b0 => ?_
  obtain ⟨K₁, k₁, E₁⟩ := H.quadraticPart_le_of_lipschitz one_pos
  obtain ⟨K₂, k₂, E₂⟩ := H.quadraticPart_le_of_lipschitz b0
  refine ⟨Real.exp b * (2 * b * Real.exp 1 + K₁ + 2 * K₂), fun F r ⟨r0, r1⟩ F0 F1 lip z s f far good int le => ?_⟩
  set t := Real.exp (Z.pos z / 2) with ht
  have t1 : 1 ≤ t := Real.one_le_exp (by linarith)
  have tt : Real.exp (Z.pos z) = t ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  clear_value t
  let φ (x : Z) := t * max (2 * r - dist x 1) 0
  let G (y : Z) := Real.exp (min (-Z.pos y - b) 0) * F y
  have Fle (y) : F y ≤ 1 := (F1 y).trans (slab_le_thickness zero_le_one y)
  have eG (y) : Z.exp y * G y = F y / Real.exp b := by
    by_cases k : F y = 0
    · simp [G, k]
    · simp only [G, min_eq_left (show -Z.pos y - b ≤ 0 by linarith [(support_subset F0 F1 k).1]), Flow.exp, Real.exp_sub, Real.exp_neg]; field_simp
  have φ0 : 0 ≤ φ := fun x => mul_nonneg (by linarith) (le_max_right ..)
  have α0 : 0 ≤ Z.shift z G := fun x => mul_nonneg (Real.exp_nonneg _) (F0 _)
  have out {x} (l : 2 * r ≤ dist x 1) : φ x = 0 := by simp [φ, l]
  have φ1 : φ ≤ constIndicatorProfile t (Z.pos ⁻¹' Icc (0 - 1) (0 + 1)) := le_indicator
    (fun x _ => mul_le_of_le_one_right (by linarith) (max_le (by linarith [dist_nonneg (x := x) (y := 1)]) zero_le_one))
    fun x m => (out (le_of_not_gt fun l => m (by simpa [abs_le] using (Z.abs_pos_sub_le x 1).trans (show _ ≤ (1 : ℝ) by linarith)))).le
  have α1 : Z.shift z G ≤ constIndicatorProfile 1 (Z.pos ⁻¹' Icc (Z.pos z - b) (Z.pos z + b)) := le_indicator (fun x _ => (mul_le_of_le_one_left (F0 _) (by simp)).trans (Fle _))
    fun x m => (mul_eq_zero_of_right _ (by_contra fun k => m (by
      obtain ⟨u, v⟩ := support_subset F0 F1 k
      rw [Z.pos_mul, Z.pos_inv] at u v; constructor <;> linarith))).le
  have φl (x y) : |φ x - φ y| ≤ t * 1 * dist x y := by
    grw [← mul_sub, abs_mul, abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, abs_sub_comm, abs_dist_sub_le, abs_of_pos (by linarith), mul_one]
  have Gl (x y) : |G x - G y| ≤ 1 * (2 / r) * dist x y := calc
    _ = |Real.exp (min (-Z.pos x - b) 0) * (F x - F y) + (Real.exp (min (-Z.pos x - b) 0) - Real.exp (min (-Z.pos y - b) 0)) * F y| := by simp only [G]; ring_nf
    _ ≤ 1 * (r⁻¹ * dist x y) + dist x y * r⁻¹ := by
      grw [abs_add_le, abs_mul, abs_mul]
      gcongr
      · simp
      · exact lip x y
      · grw [abs_exp_sub_le (min_le_right ..) (min_le_right ..), abs_min_sub_min_le_max]
        simpa [neg_add_eq_sub, abs_sub_comm] using Z.abs_pos_sub_le x y
      · exact (abs_of_nonneg (F0 y)).trans_le ((Fle y).trans ((one_le_inv₀ r0).2 (by linarith)))
    _ = _ := by ring
  have αl (x y) : |Z.shift z G x - Z.shift z G y| ≤ 1 * (2 / r) * dist x y := (Gl _ _).trans (by simp)
  have cφ := (LipschitzWith.of_dist_le' (f := φ) φl).continuous
  have cα := (LipschitzWith.of_dist_le' (f := Z.shift z G) αl).continuous
  have o := isOpenProfile_of_le cφ.lowerSemicontinuous φ0 (by linarith) φ1
  have o' := isOpenProfile_of_le cα.lowerSemicontinuous α0 zero_le_one α1
  have e₁ := E₁ _ _ _ _ (by linarith) le_rfl φ0 φ1 φl
  have e₂ := E₂ _ _ _ _ one_pos ((one_le_div r0).2 (by linarith)) α0 α1 αl
  have sφ := closure_minimal (support_subset φ0 φ1) (isClosed_Icc.preimage Z.continuous_pos)
  have sα := closure_minimal (support_subset α0 α1) (isClosed_Icc.preimage Z.continuous_pos)
  have W := weil (C := C) o o' cφ cα (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e₁) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e₂)
    (funext fun x => le_antisymm (le_of_not_gt fun l => by
      linarith [(support_subset φ0 φ1 (lt_min_iff.1 l).1.ne').2, (support_subset α0 α1 (lt_min_iff.1 l).2.ne').1]) (le_min (φ0 x) (α0 x)))
    (fun p m => (good p m).1) (fun p m v k ne x a c => by
      obtain ⟨a₁, a₂⟩ := sφ a
      obtain ⟨c₁, c₂⟩ := sα c
      simp only [Z.pos_mul, Z.pos_zpow, C.pos_frob] at c₁ c₂
      obtain l | l : (k : ℝ) ≤ 0 ∨ 2 ≤ (k : ℝ) := by norm_cast; omega
      all_goals nlinarith [(good p m).2])
    (f := fun p v => mass φ * t ^ 2 / Real.exp b * (Real.log p / p * f p v)) (fun p => ((int p).const_mul _).const_mul _) fun p m v => by
      have p0 : (0 : ℝ) < p := Nat.cast_pos.2 p.2.pos
      calc _ = Real.log p * ∫ x, φ x * (t ^ 2 / p * (f p v / Real.exp b)) := by rw [integral_mul_const, mass]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (integral_mono ((integrable o).mul_const _)
            (Continuous.integrable_of_hasCompactSupport (by fun_prop) o.compact.mul_left.mul_right) fun x => ?_) (Real.log_natCast_nonneg _)
          obtain l | l := le_or_gt (2 * r) (dist x 1)
          · simp only [out l, zero_mul, mul_zero, le_rfl]
          have : 0 ≤ φ x := φ0 x
          change _ ≤ Z.exp x * φ x * G _
          grw [le p m v x l, ← eG, mul_assoc x]
          simp only [Z.exp_mul, Z.exp_inv]
          simp only [Flow.exp, C.pos_frob, Real.exp_log p0, tt]
          exact le_of_eq (by field_simp)
  have M : t * r * r ^ n ≤ mass φ := by
    grw [ball 1 r r0 r1, setIntegral_ge_of_const_le_real (f := φ) Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne
      (fun x (m : dist x 1 < r) => mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) (by linarith)) (integrable o).integrableOn]
    exact setIntegral_le_integral (integrable o) (.of_forall φ0)
  have M0 : 0 < mass φ := lt_of_lt_of_le (by positivity) M
  have ν : comass φ ≤ Real.exp 1 * mass φ := by
    rw [mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (Z.exp_pos x).le (φ0 x)) ((integrable o).const_mul _) (.of_forall fun x => ?_)
    by_cases k : φ x = 0
    · simp only [k, mul_zero, le_rfl]
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by simpa using (support_subset φ0 φ1 k).2)) (φ0 x)
  have := comass_nonneg o.profile
  have μ : mass (Z.shift z G) ≤ 2 * b := (mass_le α0 α1 (by linarith)).trans_eq (by ring)
  simp only [integral_const_mul, ← Finset.mul_sum] at W
  grw [μ, ν, ENNReal.toReal_le_of_le_ofReal (by positivity) e₁, ENNReal.toReal_le_of_le_ofReal (by positivity) e₂, comass_shift,
    show comass G = mass F / Real.exp b by simp only [comass, eG, integral_div, mass], Flow.exp, tt, Real.exp_zero, ← le_div_iff₀' (by positivity)] at W
  have small : r ^ (n + 2) ≤ t := (pow_le_one₀ r0.le (by linarith)).trans t1
  calc _ ≤ _ := W
    _ = mass F + Real.exp b * (2 * b * Real.exp 1 / (t * t) + (K₁ / 1 + 2 * K₂ / r) / mass φ) := by field_simp; ring
    _ ≤ mass F + Real.exp b * (2 * b * Real.exp 1 / (t * r ^ (n + 2)) + (K₁ / r + 2 * K₂ / r) / (t * r * r ^ n)) := by gcongr; linarith
    _ = _ := by field_simp; ring

theorem eventually_le : ∃ c > 0, ∀ b > 0, ∃ K : ℝ, ∀ᶠ ξ in atTop, ∀ g : Z → ℝ, (∀ z, g z ≠ 0 → |Z.pos z| ≤ b) → (∀ x y, |g x - g y| ≤ 1 * dist x y) →
    ∀ (z : Z) (s : Finset Nat.Primes), Z.pos z = ξ → (∀ p, p ∈ s ↔ |Real.log p - ξ| ≤ b) →
      ∑ p ∈ s, Real.log p / p * ∫ v, g (C.frob (p, v) * z⁻¹) ∂placesOver D p ≤ (∫ z, g z) + K * Real.exp (-c * ξ) := by
  obtain ⟨n, h⟩ := H.sum_log_div_mul_integral_le_mass_add
  obtain ⟨P, P0, weights⟩ := PrimeWeights.out
  obtain ⟨c, c0, c1, hc⟩ : ∃ c > (0 : ℝ), c ≤ 4⁻¹ ∧ (n + 3) * c = 2⁻¹ :=
    ⟨2⁻¹ / (n + 3), by positivity, by field_simp; linarith [n.cast_nonneg (α := ℝ)], by field_simp⟩
  refine ⟨c, c0, fun b b0 => ?_⟩
  obtain ⟨K, h⟩ := h (b + 2) (by linarith)
  obtain ⟨B, bad⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  refine ⟨(4 * b + 3) * K + (16 * b + 12) + (2 * b + 1) * (P * Real.exp (b / 4)), ?_⟩
  filter_upwards [eventually_gt_atTop (3 * (b + 2) + 1), eventually_gt_atTop (B + b),
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos c0))).eventually_le_const (show (0 : ℝ) < 2⁻¹ by norm_num)]
    with ξ far good r1 g supp lip z s pos mem
  subst pos
  have e : Real.exp (Z.pos z / 2) * Real.exp (-c * Z.pos z) ^ (n + 2) = (Real.exp (-c * Z.pos z))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]; congr 1; push_cast; linear_combination -Z.pos z * hc
  have W := weights (Z.pos z - b) (Z.pos z + b) s (by linarith) (fun p m => (mem p).2 (abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩))
    fun p m => have := abs_le.1 ((mem p).1 m); ⟨by linarith, by linarith⟩
  grw [show -(Z.pos z - b) / 4 ≤ b / 4 + -c * Z.pos z by nlinarith, Real.exp_add] at W
  have r0 := Real.exp_pos (-c * Z.pos z)
  change Real.exp (-c * Z.pos z) ≤ _ at r1
  generalize Real.exp (-c * Z.pos z) = r at *
  have bdd (y) : |g y| ≤ 2 * b + 1 := by simpa using abs_le_of_lipschitz b0.le zero_le_one supp lip y
  have cg := (LipschitzWith.of_dist_le' (f := g) lip).continuous
  let M (y : Z) := min (max ((b + 3 * r - |Z.pos y|) / r) 0) 1
  have M0 (y) : 0 ≤ M y := by positivity
  have M1 (y) : M y ≤ 1 := min_le_right ..
  have one {y} (l : |Z.pos y| ≤ b + 2 * r) : M y = 1 := min_eq_right (le_max_of_le_left ((one_le_div r0).2 (by linarith)))
  have zero {y} (l : b + 3 * r ≤ |Z.pos y|) : M y = 0 := by simp [M, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) r0.le]
  have Ml (x y) : |M x - M y| ≤ dist x y / r := by
    grw [abs_min_sub_min_le_max, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_max_sub_max_le_abs, ← sub_div, sub_sub_sub_cancel_left, abs_div, abs_sub_comm,
      abs_abs_sub_abs_le_abs_sub, Z.abs_pos_sub_le, abs_of_pos r0]
  have Ms : M ≤ constIndicatorProfile 1 (Z.pos ⁻¹' Icc (-(b + 3 * r)) (b + 3 * r)) := le_indicator (fun y _ => M1 y) fun y m => (zero (le_of_not_ge (mt abs_le.1 m))).le
  have int (p) : Integrable (fun v => g (C.frob (p, v) * z⁻¹)) (placesOver D p) :=
    .of_bound (cg.measurable.comp ((C.measurable_frob.comp measurable_prodMk_left).mul_const _)).aestronglyMeasurable _ (.of_forall fun _ => bdd _)
  have U := h (fun y => (g y + (2 * b + 1 + 2 * r) * M y) / (4 * b + 3)) r ⟨r0, r1⟩ (fun y => div_nonneg (by
      by_cases k : g y = 0
      · rw [k]; positivity
      · rw [one (by linarith [supp y k])]; linarith [(abs_le.1 (bdd y)).1]) (by positivity))
    (le_indicator (fun y _ => (div_le_one (by positivity)).2 (by grw [M1]; linarith [(abs_le.1 (bdd y)).2])) fun y m => by
      have := lt_of_not_ge (mt abs_le.1 m)
      simp only [zero (show _ ≤ |Z.pos y| by linarith), not_not.1 (mt (supp y) (by linarith))]; simp)
    (fun x y => by
      rw [← sub_div, add_sub_add_comm, ← mul_sub, abs_div, abs_of_pos (show 0 < 4 * b + 3 by positivity)]
      grw [abs_add_le, abs_mul, Ml, lip, abs_of_pos (by positivity)]
      field_simp; gcongr _ * ?_; linarith)
    z s (fun p v => (g (C.frob (p, v) * z⁻¹) + (2 * b + 1)) / (4 * b + 3)) far
    (fun p m => have := abs_le.1 ((mem p).1 m); ⟨by_contra fun k => by linarith [bad ⟨p, k, rfl⟩], by linarith⟩)
    (fun p => ((int p).add (integrable_const _)).div_const _) fun p m v x near => by
      have a : |Z.pos (C.frob (p, v) * z⁻¹)| ≤ b := by simpa [C.pos_frob, sub_eq_add_neg] using (mem p).1 m
      generalize C.frob (p, v) * z⁻¹ = y at a
      have d : dist (x * y) y = dist x 1 := by rw [← dist_mul_right x 1 y, one_mul]
      rw [one (by linarith [Z.abs_pos_sub_le (x * y) y, abs_sub_abs_le_abs_sub (Z.pos (x * y)) (Z.pos y)])]
      gcongr ?_ / _
      linarith [(abs_le.1 (lip (x * y) y)).1]
  have ig : Integrable g := cg.integrable_of_hasCompactSupport (.of_support_subset_isCompact (Z.isCompact_setOf_pos_mem_Icc (-b) b) fun y k => abs_le.1 (supp y k))
  have iM := integrable (isOpenProfile_of_le (Continuous.lowerSemicontinuous (by fun_prop)) M0 zero_le_one Ms)
  have μ : ∫ y, M y ≤ _ := mass_le M0 Ms (by linarith)
  simp only [mass, integral_div, integral_add (int _) (integrable_const _), integral_add ig (iM.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul, e,
    ← mul_div_assoc, ← Finset.sum_div, mul_add _ _ (2 * b + 1), Finset.sum_add_distrib, ← Finset.sum_mul, div_inv_eq_mul] at U
  grw [μ, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)] at U
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 W).1 (show 0 ≤ 2 * b + 1 by positivity), mul_le_mul_of_nonneg_left r1 r0.le]

theorem hasRate : HasRate D C.frob := by
  obtain ⟨c, c0, h⟩ := H.eventually_le
  refine ⟨c, c0, fun b' => ?_⟩
  obtain ⟨b, l, b0⟩ := ((eventually_ge_atTop b').and (eventually_gt_atTop 0)).exists
  obtain ⟨K, h⟩ := h b b0
  obtain ⟨ξ, h⟩ := eventually_atTop.1 h
  obtain ⟨A, a₁, a₂⟩ := exists_ge_ge K ((∑ p ∈ Classic.below (ξ + b), Real.log p / p + (b + b)) * (2 * b + 1) / Real.exp (-c * ξ))
  have main (g : Z → ℝ) (supp : ∀ z, g z ≠ 0 → |Z.pos z| ≤ b) (lip : ∀ x y, |g x - g y| ≤ 1 * dist x y) (z) :
      |(∑' p : Nat.Primes, Real.log p / p * ∫ v, g (C.frob (p, v) * z⁻¹) ∂placesOver D p) - ∫ z, g z| ≤ A * Real.exp (-c * Z.pos z) := by
    let s := {p ∈ Classic.below (Z.pos z + b + 1) | |Real.log p.1 - Z.pos z| ≤ b}
    have mem (p) : p ∈ s ↔ |Real.log p - Z.pos z| ≤ b :=
      Finset.mem_filter.trans (and_iff_right_of_imp fun l => Classic.mem_below.2 (by linarith [(abs_le.1 l).2]))
    rw [tsum_eq_sum (s := s) fun p n => by
      have (v : L.Place) : g (C.frob (p, v) * z⁻¹) = 0 := by_contra fun k => n ((mem p).2 (by simpa [C.pos_frob, sub_eq_add_neg] using supp _ k))
      simp [this]]
    obtain far | near := le_or_gt ξ (Z.pos z)
    · have u := h _ far g supp lip z s rfl mem
      have v := h _ far (-g ·) (by simpa using supp) (fun x y => by rw [neg_sub_neg, abs_sub_comm]; exact lip x y) z s rfl mem
      simp only [integral_neg, mul_neg, Finset.sum_neg_distrib] at v
      grw [← a₁, abs_le]; constructor <;> linarith
    · have bdd (y) : ‖g y‖ ≤ 2 * b + 1 := by simpa using abs_le_of_lipschitz b0.le zero_le_one supp lip y
      have w (p : Nat.Primes) : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
      have := Finset.sum_nonneg (s := Classic.below (ξ + b)) fun p _ => w p
      grw [← a₂, ← show -c * ξ ≤ -c * Z.pos z by nlinarith, div_mul_cancel₀ _ (Real.exp_ne_zero _), add_mul, abs_sub, Finset.sum_mul]
      refine add_le_add ((norm_sum_le_of_le (E := ℝ) _ fun p _ => norm_mul_le_of_le (abs_of_nonneg (w p)).le ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun p m => Classic.mem_below.2 (by linarith [(abs_le.1 ((mem p).1 m)).2])) fun p _ _ => mul_nonneg (w p) (by positivity))) ?_
      · exact (norm_integral_le_of_norm_le_const (.of_forall fun _ => bdd _)).trans (by simp)
      · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Z.pos ⁻¹' Icc (-b) b) fun y m => by_contra fun k => m (abs_le.1 (supp y k))]
        exact (norm_setIntegral_le_of_norm_le_const (Z.isCompact_preimage_pos isCompact_Icc).measure_lt_top fun y _ => bdd y).trans
          (by simp [measureReal_def, Z.volume_preimage_pos, b0.le, mul_comm])
  refine ⟨A, fun g Q supp lip z => ?_⟩
  replace supp (z k) := (supp z k).trans l
  have q : 0 ≤ Q := (abs_nonneg _).trans ((lip (Z.real 1) 1).trans (by simp))
  obtain rfl | p := q.eq_or_lt
  · have (y : Z) : g y = 0 := by simpa using abs_le_of_lipschitz b0.le q supp lip y
    simp [this]
  have := main (g · / Q) (by simpa [p.ne'] using supp) (fun x y => by rw [← sub_div, abs_div, abs_of_pos p, one_mul, div_le_iff₀' p]; exact lip x y) z
  simp only [integral_div, ← mul_div_assoc, tsum_div_const, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p] at this
  linarith

end HasNoDiffusionPart
end FiniteCoverTheory
