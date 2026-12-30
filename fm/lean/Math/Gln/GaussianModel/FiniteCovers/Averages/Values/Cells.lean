import Gln.GaussianModel.FiniteCovers.Cells.BallVolumes
import Gln.GaussianModel.FiniteCovers.Cells.FinePartitions
import Gln.GaussianModel.FiniteCovers.Cells.Energy
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Cells

noncomputable section
namespace FiniteCoverTheory.LieCells
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Cells.Build MeasureTheory Set Real Metric
open GaussianFoundations.Rules (IsOpenProfile mass)
open scoped ENNReal Pointwise

variable {Y : Flow}

theorem isOpenProfile_of_subset {U : Set Y} (o : IsOpen U) {x : Y} {r : ℝ} (s : U ⊆ closedBall x r) : IsOpenProfile (constIndicatorProfile 1 U) :=
  Motives.Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one o (a := Y.pos x - r) (b := Y.pos x + r) fun z m => by
    have := abs_le.1 ((Y.abs_pos_sub_le z x).trans (s m)); constructor <;> linarith

theorem mass_slab_one_eq_volume {U : Set Y} (m : MeasurableSet U) : mass (constIndicatorProfile 1 U) = volume.real U := integral_indicator_one m

theorem slab_one_pos_iff {U : Set Y} {z} : 0 < constIndicatorProfile 1 U z ↔ z ∈ U := by by_cases h : z ∈ U <;> simp [constIndicatorProfile, h]

theorem slab_one_le_one (U : Set Y) (z) : constIndicatorProfile 1 U z ≤ 1 := by by_cases h : z ∈ U <;> simp [constIndicatorProfile, h]

theorem variation_le_two {α : Y → ℝ} (o : IsOpenProfile α) (u) : variation α u ≤ 2 * mass α := by
  have i := o.profile.integrable
  refine (integral_mono ((i.comp_mul_right u).sub i).abs ((i.comp_mul_right u).add i) fun z => ?_).trans ?_
  · exact (abs_sub ..).trans (by simp [abs_of_nonneg (o.nonneg _)])
  · rw [integral_add' (i.comp_mul_right u) i, integral_mul_right_eq_self α, mass, two_mul]

variable [Linear Y]

variable (Y) in
theorem exists_ball : ∃ K ≥ 1, ∀ r > 0, ∃ s ∈ Ioo r (2 * r), ∀ u : Y,
    variation (constIndicatorProfile 1 (ball (1 : Y) s)) u ≤ K / r * volume.real (ball (1 : Y) s) * dist u 1 := by
  obtain ⟨K, k⟩ := Linear.exists_radius Y
  refine ⟨|K| + 2, by linarith [abs_nonneg K], fun r p => (k r p).imp fun s ⟨m, k⟩ => ⟨m, fun u => ?_⟩⟩
  obtain rfl | n := eq_or_ne u 1
  · simp [variation]
  obtain l | l := le_total r (dist u 1)
  · grw [variation_le_two (isOpenProfile_of_subset isOpen_ball ball_subset_closedBall), mass_slab_one_eq_volume measurableSet_ball, ← l, ← abs_nonneg K]
    field_simp; linarith
  have ms : MeasurableSet {z : Y | dist z 1 < 3 * r ∧ |dist z 1 - s| ≤ dist u 1} := measurableSet_setOfPred.2 (by fun_prop)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((integrableOn_const (C := (1 : ℝ))
    (s := {z : Y | dist z 1 < 3 * r ∧ |dist z 1 - s| ≤ dist u 1})
    (ne_top_of_le_ne_top (measure_ball_lt_top (x := (1 : Y))).ne (measure_mono fun _ => And.left))).integrable_indicator ms) (.of_forall fun z => ?_)).trans ?_
  · have a := abs_dist_sub_le (z * u) (z * 1) 1
    rw [dist_mul_left, mul_one, abs_le] at a
    have := m.2; clear * - this a l p
    simp only [constIndicatorProfile, indicator, mem_ball, mem_ofPred_eq, abs_le]; split_ifs <;> grind
  · grw [integral_indicator_const _ ms, smul_eq_mul, k _ (dist_pos.2 n), show K ≤ |K| + 2 by linarith [le_abs_self K],
      measureReal_mono (ball_subset_ball m.1.le) measure_ball_lt_top.ne]
    exact le_of_eq (by ring)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : Motives.Curve D Y} {ι : ℂˣ →ₜ* Y} (H : HasNoDiffusionPart C.energy ι)
include H

theorem exists_shape : ∃ K : ℝ, ∀ j ≥ 1, ∀ M ≥ K * j, ∃ F : Shape C (exp (-j) ^ 2) 0 M, ∀ z, 0 < F.outer z → z ∈ ball 1 (exp (-j) ^ 2) := by
  obtain ⟨K, one, k⟩ := exists_ball Y
  obtain ⟨E, pE, e⟩ := H.sum_le 1
  obtain ⟨n, d⟩ := Linear.doubling Y
  refine ⟨3 * E * (2 + 4 * K + 2) + 2 ^ n, fun j l M big => ?_⟩
  have small : exp (-j) ^ 2 ≤ 1 := pow_le_one₀ (exp_nonneg _) (exp_le_one_iff.2 (by linarith))
  have lg : log (2 + K / (exp (-j) ^ 2 / 4)) ≤ (2 + 4 * K + 2) * j := by
    grw [show 2 + K / (exp (-j) ^ 2 / 4) ≤ (2 + 4 * K) / exp (-j) ^ 2 by field_simp; linarith, log_div (by positivity) (by positivity),
      log_le_self (x := 2 + 4 * K) (by positivity), log_pow, log_exp]
    push_cast; nlinarith
  have pℓ : 0 < exp (-j) ^ 2 := by positivity
  generalize exp (-j) ^ 2 = ℓ at *
  obtain ⟨s, ⟨a, b⟩, k⟩ := k (ℓ / 4) (by positivity)
  have ps : 0 < s := by linarith
  have o : IsOpenProfile (constIndicatorProfile 1 (ball (1 : Y) s)) := isOpenProfile_of_subset isOpen_ball ball_subset_closedBall
  have pV : 0 < volume.real (ball (1 : Y) s) := ENNReal.toReal_pos (measure_ball_pos _ _ ps).ne' measure_ball_lt_top.ne
  replace e := e Unit (fun _ => constIndicatorProfile 1 (ball 1 s)) 1 0 _ (K / (ℓ / 4) * volume.real (ball (1 : Y) s)) one_pos pV (by positivity) (fun _ => o)
    (fun _ => indicator_le_indicator_of_subset (fun z m => by
      have := abs_le.1 ((Y.abs_pos_sub_le z 1).trans (mem_ball.1 m).le); simp at this; constructor <;> linarith) fun _ => zero_le_one)
    (by simp [mass_slab_one_eq_volume measurableSet_ball]) (by simpa using k)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_pow, exp_zero, mul_one, mul_div_cancel_right₀ _ pV.ne'] at e
  set α := Y.shift (Y.real (ℓ / 2)) (constIndicatorProfile 1 (ball 1 s))
  have mem {z} : 0 < α z ↔ dist z (Y.real (ℓ / 2)) < s := slab_one_pos_iff.trans (by rw [mem_ball, ← dist_mul_right _ _ (Y.real (ℓ / 2))]; simp)
  have vol : mass α = volume.real (ball (1 : Y) s) := by rw [Rules.mass_shift, mass_slab_one_eq_volume measurableSet_ball]
  have en : C.energy α ≤ .ofReal (M * mass α) := by
    grw [C.energy_shift o, e, Y.exp_real, ← ENNReal.ofReal_mul (exp_nonneg _), lg, show ℓ / 2 ≤ 1 by linarith, exp_one_lt_three, vol, big]
    gcongr ENNReal.ofReal ?_; linarith [show 0 ≤ 2 ^ n * j * volume.real (ball (1 : Y) s) by positivity]
  refine ⟨⟨α, α, o.shift _, o.shift _, fun _ => slab_one_le_one _ _, fun _ => le_rfl, fun p => (indicator_of_mem (slab_one_pos_iff.1 p) fun _ => (1 : ℝ)), fun {z} p => ?_, vol ▸ pV,
    by simp, en, en, ?_⟩, fun z p => ?_⟩
  · have := abs_lt.1 ((Y.abs_pos_sub_le ..).trans_lt (mem.1 p)); rw [Y.pos_real] at this; constructor <;> linarith
  · refine (measure_mono (t := ball 1 (2 * s)) ?_).trans ?_
    · rintro _ ⟨x, u, y, v, rfl⟩
      rw [mem_ball, ← mul_inv_cancel x, dist_mul_left]; linarith [mem.1 u, mem.1 v, dist_triangle_right y x⁻¹ (Y.real (ℓ / 2))]
    · grw [← ofReal_measureReal measure_ball_lt_top.ne, d 1 1 s 2 ps le_rfl, vol, big, l]; gcongr; simp; positivity
  · have := Y.dist_real (ℓ / 2) 0
    rw [Y.real_zero, sub_zero, abs_of_pos (half_pos pℓ)] at this
    rw [mem_ball]; linarith [mem.1 p, dist_triangle z (Y.real (ℓ / 2)) 1]

theorem exists_tiling : ∃ K : ℝ, ∀ j ≥ 4, ∀ ρ ≥ 0, ∀ J ⊆ Icc (-ρ) ρ, ∀ ν ≥ K * (ρ + 1) * exp (-j),
    Nonempty (Tiling C J (closedBall 1 (exp (-j))) (ball 1 (exp (-j) ^ 2)) (exp (-j)) ν (K * (ρ + 1) ^ 2 * exp ρ * j)) := by
  classical
  obtain ⟨K, k⟩ := Linear.exists_cells Y
  obtain ⟨E, pE, e⟩ := H.strip_cells_le
  refine ⟨K + 1 + 4 * E * (2 * K + 3), fun j l ρ pρ J sub ν big => ?_⟩
  have small : exp (-j) < 1 / 4 := by rw [exp_neg, one_div]; gcongr; linarith [add_one_le_exp j]
  have lg : log (2 * ((K + 1) * (ρ + 1) / exp (-j)) / 1) ≤ (2 * K + 3) * (ρ + 1) * j := by
    grw [div_one, ← mul_div_assoc, log_div (by positivity) (by positivity), log_exp, log_le_self (by positivity)]
    nlinarith [show 0 ≤ (K + 1) * (ρ + 1) by positivity]
  have pℓ := exp_pos (-j)
  generalize exp (-j) = ℓ at *
  obtain ⟨n, U, -, f, -, diam⟩ := k ℓ ⟨pℓ, by linarith⟩ 0 (ρ + 1) (by simpa)
  replace f := f.mono (M := (K + 1) * (ρ + 1) / ℓ) le_rfl (by gcongr; simp)
  let I := {i // ∃ x ∈ U i, Y.pos x ∈ J}
  choose x mem inJ using fun i : I => i.2
  have near {i : I} {z} (m : z ∈ U i) : dist z (x i) ≤ ℓ :=
    dist_comm z _ ▸ diam i _ (mem i) z m ⟨by linarith [(sub (inJ i)).1], by linarith [(sub (inJ i)).2]⟩
  have pos {i : I} {z} (m : z ∈ U i) := (Y.abs_pos_sub_le ..).trans (near m)
  have o (i : I) := isOpenProfile_of_subset (f.isOpen i) fun _ => near
  have total : ∑ i : I, C.energy (constIndicatorProfile 1 (U i)) ≤ .ofReal ((K + 1 + 4 * E * (2 * K + 3)) * (ρ + 1) ^ 2 * exp ρ * j) := by
    let a (k : ℕ) : ℝ := -ρ - 1 / 4 + k / 2
    have one (i : I) : C.energy (constIndicatorProfile 1 (U i)) ≤ ∑ k ∈ .range (⌊4 * ρ⌋₊ + 1), C.energy ((U i).indicator (constIndicatorProfile 1 (Y.pos ⁻¹' Ioo (a k) (a k + 1)))) := by
      have ⟨u, v⟩ := sub (inJ i)
      refine le_trans ?_ (Finset.single_le_sum (a := ⌊2 * (Y.pos (x i) + ρ)⌋₊) (by simp) (Finset.mem_range_succ_iff.2 (Nat.floor_mono (by linarith))))
      refine le_of_eq (congrArg _ (indicator_congr fun z m => (indicator_of_mem ?_ fun _ => (1 : ℝ)).symm))
      have := abs_le.1 (pos m); have := Nat.floor_le (a := 2 * (Y.pos (x i) + ρ)) (by linarith); have := Nat.lt_floor_add_one (2 * (Y.pos (x i) + ρ))
      constructor <;> simp only [a] <;> linarith
    have two (k) (m : k ∈ Finset.range (⌊4 * ρ⌋₊ + 1)) :
        ∑ i : I, C.energy ((U i).indicator (constIndicatorProfile 1 (Y.pos ⁻¹' Ioo (a k) (a k + 1)))) ≤ .ofReal (E * exp ρ * ((2 * K + 3) * (ρ + 1) * j)) := by
      have u := (Nat.le_floor_iff (by positivity)).1 (Finset.mem_range_succ_iff.1 m); have := k.cast_nonneg (α := ℝ)
      have le : a k ≤ ρ := by simp only [a]; linarith
      have := e _ U 1 1 (a k) 1 _ one_pos (by simp) (by rw [one_le_div pℓ]; nlinarith [K.cast_nonneg (α := ℝ)])
        (f.mono (fun z m => ⟨by have := m.1; simp only [a] at this; linarith, by linarith [m.2]⟩) le_rfl) (by simp) fun _ _ => by simp; positivity
      simp only [one_mul, one_pow, mul_one] at this
      refine le_trans ?_ (this.trans (by grw [lg, le]))
      exact le_self_add.trans (Fintype.sum_subtype_add_sum_subtype _ fun i => C.energy ((U i).indicator _)).le
    grw [Finset.sum_le_sum fun i _ => one i, Finset.sum_comm, Finset.sum_le_card_nsmul _ _ _ two, ← ENNReal.ofReal_nsmul, Finset.card_range, nsmul_eq_mul,
      Nat.cast_succ, Nat.floor_le (by positivity), show 4 * ρ + 1 ≤ 4 * (ρ + 1) by linarith]
    gcongr ENNReal.ofReal ?_; linarith [show 0 ≤ (K + 1) * (ρ + 1) ^ 2 * exp ρ * j by positivity]
  have finite (i : I) := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top (by simp) total) i (by simp)
  refine ⟨{ I, ψ i := constIndicatorProfile 1 (U i), core i := {z | ball z (ℓ ^ 2) ⊆ U i}, profiles := ⟨o, finite, ?_⟩, le_one _ := slab_one_le_one _
            pos_near p := ⟨_, inJ _, pos (slab_one_pos_iff.1 p)⟩, near {i z z'} p q := ?_, measurable i := ?_, loss := ?_
            energy_le := ENNReal.toReal_sum (fun i _ => finite i) ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) total
            eq_one m := indicator_of_mem (m (mem_ball_self (by positivity))) _
            plateau {i z s} m k := indicator_of_mem (m (by simpa using (dist_mul_right s 1 z).trans_lt k)) _ }⟩
  · exact fun p q => Subtype.ext (f.disjoint.eq (not_disjoint_iff.2 ⟨_, slab_one_pos_iff.1 p, slab_one_pos_iff.1 q⟩))
  · have := abs_le.1 (pos (slab_one_pos_iff.1 p)); have ⟨u, v⟩ := sub (inJ i)
    rw [mem_closedBall, ← mul_inv_cancel z', dist_mul_right]
    exact diam i z (slab_one_pos_iff.1 p) z' (slab_one_pos_iff.1 q) ⟨by linarith, by linarith⟩
  · convert (isOpen_thickening (δ := ℓ ^ 2) (E := (U i)ᶜ)).measurableSet.compl
    ext z; simp only [mem_ofPred_eq, mem_compl_iff, mem_thickening_iff, subset_def, mem_ball']; grind
  · refine ((f.le (ℓ ^ 2) (by positivity)).trans' (measure_mono ?_)).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ big))
    · exact fun z ⟨u, v⟩ => ⟨⟨by linarith [(sub u).1], by linarith [(sub u).2]⟩, fun i s => v (mem_iUnion.2 ⟨⟨i, z, s (mem_ball_self (by positivity)), u⟩, s⟩)⟩
    · field_simp; simp; positivity

end FiniteCoverTheory.LieCells
