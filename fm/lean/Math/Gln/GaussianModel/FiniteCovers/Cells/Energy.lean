import Gln.GaussianModel.FiniteCovers.Cells.BallVolumes
import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations MeasureTheory Set Metric Cells
open GaussianFoundations.Rules (IsOpenProfile mass mass_nonneg)
open GaussianFoundations.Motives (constIndicatorProfile)
open scoped ENNReal
variable {Z : Flow} {E : (Z → ℝ) → ℝ≥0∞} {ι : ℂˣ →ₜ* Z} {α χ ψ : Z → ℝ} {U : Set Z} {a b h N : ℝ}

namespace Cells

theorem slab_le_thickness (n : 0 ≤ h) (z) : constIndicatorProfile h U z ≤ h := indicator_le' (fun _ _ => le_rfl) (fun _ _ => n) z

theorem slab_mono {V : Set Z} (n : 0 ≤ h) (s : U ⊆ V) : constIndicatorProfile h U ≤ constIndicatorProfile h V := indicator_le_indicator_of_subset s fun _ => n

theorem support_subset (n : 0 ≤ α) (l : α ≤ constIndicatorProfile h U) : Function.support α ⊆ U :=
  fun z m => by_contra fun k => m (le_antisymm (by simpa [constIndicatorProfile, k] using l z) (n z))

theorem isOpenProfile_of_le (c : LowerSemicontinuous α) (n : 0 ≤ α) (p : 0 ≤ h) (l : α ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc a b)) : IsOpenProfile α :=
  ⟨n, c, ⟨h, forall_mem_range.2 fun z => (l z).trans (slab_le_thickness p z)⟩, .of_support_subset_isCompact (Z.isCompact_setOf_pos_mem_Icc a b) (support_subset n l)⟩

theorem lowerSemicontinuous_indicator₂ (c : LowerSemicontinuous α) (n : 0 ≤ α) (o : IsOpen U) : LowerSemicontinuous (U.indicator α) := fun z t l => by
  by_cases m : z ∈ U
  · filter_upwards [o.mem_nhds m, c z t (by simpa [m] using l)] with y a b; simpa [a]
  · exact .of_forall fun y => lt_of_lt_of_le (by simpa [m] using l) (indicator_nonneg (fun z _ => n z) y)

theorem isOpenProfile_cell (p : IsOpenProfile α) (o : IsOpen U) : IsOpenProfile (U.indicator α) :=
  ⟨indicator_nonneg fun z _ => p.nonneg z, lowerSemicontinuous_indicator₂ p.lsc p.nonneg o, p.bdd.range_mono _ (indicator_le_self' fun z _ => p.nonneg z),
    p.compact.mono (by simp)⟩

theorem isOpenProfile_strip (p : 0 ≤ h) (a b) : IsOpenProfile (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)) :=
  isOpenProfile_of_le ((isOpen_Ioo.preimage Z.continuous_pos).lowerSemicontinuous_indicator p) (indicator_nonneg fun _ _ => p) p
    (slab_mono p (preimage_mono Ioo_subset_Icc_self))

theorem mass_strip (l : a ≤ b) : mass (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)) = (b - a) * h := by
  rw [mass, constIndicatorProfile, integral_indicator_const _ (Z.measurable_pos measurableSet_Ioo)]; simp [measureReal_def, Z.volume_preimage_pos, l]

theorem integrable (p : IsOpenProfile α) : Integrable α := p.profile.integrable

theorem integrable_moved (p : IsOpenProfile α) (u : Z) : Integrable fun z => |α (z * u) - α z| :=
  (((integrable p).comp_mul_right u).sub (integrable p)).abs

theorem sum_indicator_le {I : Type*} [Fintype I] {U : I → Set Z} (d : Pairwise fun i j => Disjoint (U i) (U j)) {z} (n : 0 ≤ α z) :
    ∑ i, (U i).indicator α z ≤ α z := by
  rw [← Finset.indicator_biUnion_apply _ _ (d.set_pairwise _)]; exact indicator_apply_le' (fun _ => le_rfl) fun _ => n

theorem exists_two_pow {x : ℝ} (l : 2 ≤ x) : ∃ k : ℕ, x * 2⁻¹ ^ k ≤ 1 ∧ k + 1 ≤ 6 * Real.log x := by
  obtain ⟨k, a, b⟩ := exists_nat_pow_near (one_le_two.trans l) one_lt_two
  refine ⟨k + 1, by rw [inv_pow]; exact mul_inv_le_one_of_le₀ b.le (by positivity), ?_⟩
  have := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at this
  push_cast
  nlinarith [Real.log_le_log two_pos l, Real.one_sub_inv_le_log_of_pos two_pos, k.cast_nonneg (α := ℝ)]

end Cells

theorem variation_nonneg (α : Z → ℝ) (u) : 0 ≤ variation α u := integral_nonneg fun _ => abs_nonneg _

@[simp] theorem variation_one (α : Z → ℝ) : variation α 1 = 0 := by simp [variation]

theorem variation_le_mass (p : IsOpenProfile α) (u) : variation α u ≤ 2 * mass α := by
  have i := (integrable p).comp_mul_right u
  refine (integral_mono (integrable_moved p u) (i.add (integrable p)) fun z => (abs_sub ..).trans_eq ?_).trans_eq ?_
  · rw [abs_of_nonneg (p.nonneg _), abs_of_nonneg (p.nonneg _)]; rfl
  · rw [integral_add' i (integrable p), integral_mul_right_eq_self, two_mul, mass]

theorem variation_mul_le (p : IsOpenProfile α) (u v) : variation α (u * v) ≤ variation α u + variation α v := by
  have i := (integrable_moved p v).comp_mul_right u
  refine (integral_mono (integrable_moved p _) (i.add (integrable_moved p u)) fun z => ?_).trans_eq ?_
  · simpa [mul_assoc] using abs_sub_le ..
  · rw [integral_add' i (integrable_moved p u), integral_mul_right_eq_self fun z => |α (z * v) - α z|, add_comm]; rfl

theorem variation_le_volume {u : Z} (f : volume U ≠ ∞) (l : ∀ z, |α (z * u) - α z| ≤ h) (e : ∀ z ∉ U, α (z * u) = α z) :
    variation α u ≤ h * volume.real U := by
  rw [variation, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z m => by simp [e z m]]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (E := ℝ) f.lt_top fun z _ => by simpa using l z)

theorem variation_lipschitz (p : IsOpenProfile α) (n : 0 ≤ N) (lip : ∀ x y, |α x - α y| ≤ N * dist x y) (u) :
    variation α u ≤ N * dist u 1 * (2 * volume.real (Function.support α)) := by
  have f := ((measure_mono subset_closure).trans_lt (p.compact.measure_lt_top (μ := volume))).ne
  refine (variation_le_volume (h := N * dist u 1) (U := (· * u) ⁻¹' α.support ∪ α.support) (measure_union_ne_top (by rwa [measure_preimage_mul_right]) f)
    (fun z => by simpa using lip (z * u) z) (by simp +contextual)).trans ?_
  grw [measureReal_union_le, measureReal_def, measure_preimage_mul_right, two_mul]; rfl

theorem variation_colours (c : ∀ z t, z * Z.real t ∈ U ↔ z ∈ U) {u} (m : ∀ z, z * u ∈ U ↔ z ∈ U) (p : 0 ≤ h) (a b) :
    variation (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b ∩ U)) u ≤ h * (4 * |Z.pos u| * (Zeros.haar Z).real {g | g.1 ∈ U}) := by
  have e := volume_colours c (closedBall a |Z.pos u| ∪ closedBall b |Z.pos u|)
  have n (z) : 0 ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo a b ∩ U) z := indicator_nonneg (fun _ _ => p) z
  refine (variation_le_volume (e.trans_ne (ENNReal.mul_ne_top (measure_union_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne) (by finiteness)))
    (fun z => abs_sub_le_of_nonneg_of_le (n _) (slab_le_thickness p _) (n _) (slab_le_thickness p _)) fun z k => ?_).trans ?_
  · classical
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_closedBall, Real.dist_eq] at k
    simp only [constIndicatorProfile, indicator_apply, mem_inter_iff, m, mem_preimage, Z.pos_mul, mem_Ioo]
    exact if_congr (by grind) rfl rfl
  · grw [measureReal_def, e, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, measureReal_union_le]
    exact le_of_eq (by simp only [Real.volume_real_closedBall (abs_nonneg _)]; ring)

theorem variation_strip (p : 0 ≤ h) (a b) (u : Z) : variation (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)) u ≤ h * (4 * dist u 1) := by
  have := variation_colours (U := univ) (u := u) (by simp) (by simp) p a b
  grw [← Z.abs_pos_sub_le]; simpa using this

theorem variation_mul (p : IsOpenProfile ψ) (m : ∀ z, χ z ∈ Icc 0 1) (lip : ∀ x y, |χ x - χ y| ≤ N * dist x y) (u) :
    variation (χ * ψ) u ≤ variation ψ u + N * dist u 1 * mass ψ := by
  have i := (integrable p).const_mul (N * dist u 1)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((integrable_moved p u).add i) (.of_forall fun z => ?_)).trans_eq ?_
  · calc _ = |χ (z * u) * (ψ (z * u) - ψ z) + (χ (z * u) - χ z) * ψ z| := by simp only [Pi.mul_apply]; ring_nf
      _ ≤ _ := by grw [abs_add_le, abs_mul, abs_mul, lip, abs_of_nonneg (m _).1, (m _).2, abs_of_nonneg (p.nonneg z)]; simp
  · rw [integral_add' (integrable_moved p u) i, integral_const_mul]; rfl

theorem IsFine.sum_mass_le {I : Type*} [Fintype I] {U : I → Set Z} {B} (f : IsFine B N U) (p : IsOpenProfile ψ) : ∑ i, mass ((U i).indicator ψ) ≤ mass ψ :=
  have i (i) (_ : i ∈ Finset.univ) := integrable (isOpenProfile_cell p (f.isOpen i))
  (integral_finsetSum _ i).ge.trans (integral_mono (integrable_finsetSum _ i) (integrable p) fun z => sum_indicator_le f.disjoint (p.nonneg z))

theorem IsFine.sum_variation_le {I : Type*} [Fintype I] {U : I → Set Z} {B} (f : IsFine B N U) (n : 0 ≤ N) (p : IsOpenProfile ψ) (l : ∀ z, ψ z ≤ h)
    (s : Function.support ψ ⊆ B) (u) : ∑ i, variation ((U i).indicator ψ) u ≤ variation ψ u + 4 * h * N * dist u 1 := by
  obtain rfl | ne := eq_or_ne u 1
  · simp
  have d := dist_pos.2 ne
  have z (z) : 0 ≤ ψ z := p.nonneg z
  have := (z 1).trans (l 1)
  obtain ⟨S, sub, m, vol⟩ := exists_measurable_superset volume (B ∩ edge U (2 * dist u 1))
  replace vol := vol.trans_le (f.le _ (by positivity))
  have i (i) (_ : i ∈ Finset.univ) := integrable_moved (isOpenProfile_cell p (f.isOpen i)) u
  have j : Integrable (S.indicator fun _ => 2 * h) := (integrable_indicator_iff m).2 (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top vol))
  refine (integral_finsetSum _ i).ge.trans ((integral_mono (integrable_finsetSum _ i) ((integrable_moved p u).add j) fun x => ?_).trans ?_)
  · have pos : 0 ≤ S.indicator (fun _ => 2 * h) x := indicator_nonneg (fun _ _ => by positivity) x
    by_cases e : x ∈ edge U (2 * dist u 1)
    · have : 2 * ψ x ≤ S.indicator (fun _ => 2 * h) x := by
        by_cases k : ψ x = 0
        exacts [by simpa [k], by simpa [sub ⟨s k, e⟩] using l x]
      calc _ ≤ ∑ i, ((U i).indicator ψ (x * u) + (U i).indicator ψ x) := Finset.sum_le_sum fun i _ =>
            (abs_sub ..).trans_eq (by simp only [abs_of_nonneg (indicator_nonneg (fun y _ => z y) _)])
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Pi.add_apply]
          linarith [sum_indicator_le f.disjoint (z x), sum_indicator_le f.disjoint (z (x * u)), le_abs_self (ψ (x * u) - ψ x)]
    · obtain ⟨i, s⟩ := not_forall_not.1 e
      have a : x ∈ U i := s (by simpa)
      have b : x * u ∈ U i := s (by simp; linarith)
      dsimp only
      rw [Fintype.sum_eq_single i fun j n => by simp [(f.disjoint n).notMem_of_mem_right a, (f.disjoint n).notMem_of_mem_right b]]
      simpa [a, b]
  · grw [integral_add' (integrable_moved p u) j, integral_indicator_const _ m, smul_eq_mul, measureReal_def, ENNReal.toReal_le_of_le_ofReal (by positivity) vol]
    exact le_of_eq (by rw [variation]; ring)

variable (Z) in
theorem exists_modulus [Linear Z] : ∃ K > 0, ∀ (I : Type) [Fintype I] (α : I → Z → ℝ) (N : ℝ), 0 ≤ N → (∀ i, IsOpenProfile (α i)) →
    (∀ u, ∑ i, variation (α i) u ≤ N * dist u 1) → ∀ r > 0, ∃ m : I → ℝ, (∀ i u, dist u 1 ≤ r → variation (α i) u ≤ m i) ∧ ∑ i, m i ≤ K * N * r := by
  obtain ⟨n, double⟩ := Linear.doubling Z
  refine ⟨4 * 2 ^ n, by positivity, fun I _ α N z o h r p => ?_⟩
  have V : 0 < volume.real (ball (1 : Z) r) := ENNReal.toReal_pos (measure_ball_pos _ _ p).ne' measure_ball_lt_top.ne
  have int (i u r) : IntegrableOn (fun v => variation (α i) (u * v)) (ball 1 r) := by
    have := (o i).lsc.measurable
    refine .of_bound measure_ball_lt_top (StronglyMeasurable.integral_prod_right (f := fun v z => |α i (z * (u * v)) - α i z|)
      (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))).aestronglyMeasurable _
      (.of_forall fun v => (abs_of_nonneg (variation_nonneg ..)).trans_le (variation_le_mass (o i) _))
  have int' (i r) : IntegrableOn (variation (α i)) (ball 1 r) := by simpa using int i 1 r
  refine ⟨fun i => 2 / volume.real (ball (1 : Z) r) * ∫ v in ball 1 (2 * r), variation (α i) v, fun i u l => ?_, ?_⟩
  · have big (u : Z) (l : dist u 1 ≤ r) : ∫ v in ball 1 r, variation (α i) (u * v) ≤ ∫ v in ball 1 (2 * r), variation (α i) v := by
      rw [show ball 1 r = (u * ·) ⁻¹' ball u r by simp, (measurePreserving_mul_left volume u).setIntegral_preimage_emb (measurableEmbedding_mulLeft u)]
      exact setIntegral_mono_set (int' i _) (.of_forall (variation_nonneg _)) (.of_forall (ball_subset_ball' (by linarith)))
    have inv (v) : variation (α i) v⁻¹ = variation (α i) v := by rw [variation, ← integral_mul_right_eq_self _ v]; simp [variation, abs_sub_comm]
    have := setIntegral_ge_of_const_le_real (c := variation (α i) u) measurableSet_ball measure_ball_lt_top.ne
      (fun v _ => by simpa [inv] using variation_mul_le (o i) (u * v) v⁻¹) ((int i u r).add (int i 1 r))
    rw [integral_add' (int ..) (int ..)] at this
    dsimp only
    rw [div_mul_eq_mul_div, le_div_iff₀ V]
    linarith [big u l, big 1 (by simpa using p.le)]
  · have := (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball 1 (2 * r)) (f := fun v => ∑ i, variation (α i) v)
      (C := N * (2 * r)) measure_ball_lt_top fun v m =>
      (abs_of_nonneg (Finset.sum_nonneg fun _ _ => variation_nonneg ..)).trans_le ((h v).trans (by gcongr; exact le_of_lt m)))
    grw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => int' i _, this, double 1 1 r 2 p le_rfl]
    exact le_of_eq (by field_simp; ring)

namespace HasNoDiffusionPart
variable (H : HasNoDiffusionPart E ι)
include H

theorem le_tail (b : ℝ) : ∃ C > 0, ∀ (α : Z → ℝ) (h ξ : ℝ) (n : ℕ) (m : ℕ → ℝ), 0 < h → IsOpenProfile α → α ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc (ξ - b) (ξ + b)) →
    Summable m → (∀ k g u, ‖u.1 - 1‖ ≤ 2⁻¹ ^ (k + n) → variation α (g * ι u * g⁻¹) ≤ m k) →
      E α ≤ .ofReal (C * h * Real.exp ξ * ((2 * n + 1) * mass α + ∑' k, m k)) := by
  obtain ⟨C, le⟩ := H.le (b + 1)
  refine ⟨max C 1, by positivity, fun α h ξ n m p o l s var => ?_⟩
  let β (z) := h⁻¹ * α (Z.real ξ * z)
  have O : IsOpenProfile β := (o.comp (.mulLeft (Z.real ξ))).smul (inv_pos.2 p).le
  have V (u) : variation β u = h⁻¹ * variation α u := by
    simp only [variation, β, ← mul_sub, abs_mul, integral_const_mul, ← mul_assoc, abs_inv, abs_of_pos p]
    rw [integral_mul_left_eq_self fun z => |α (z * u) - α z|]
  have S : HasSum (fun k => if k < n then 2 * mass α else m (k - n)) (∑' k, m k + n * (2 * mass α)) := by
    convert (hasSum_nat_add_iff n).1 _ using 2
    · simp +contextual [Finset.sum_ite_of_true]
    · infer_instance
    · simpa using s.hasSum
  have := le β _ O (fun z => ?_) (S.mul_left h⁻¹).summable fun k g u near => ?_
  · have z : 0 ≤ ∑' k, m k := tsum_nonneg fun k => (variation_nonneg ..).trans (var k 1 1 (by simp))
    have := mass_nonneg o.profile
    calc _ = .ofReal (h ^ 2 * Real.exp ξ) * E β := by simpa [β, p.ne', Z.real_comm] using H.smul (Z.real ξ) O p
      _ ≤ .ofReal (C * h * Real.exp ξ * ((2 * n + 1) * mass α + ∑' k, m k)) := by
        grw [‹E β ≤ _›, ← ENNReal.ofReal_mul (by positivity), (S.mul_left _).tsum_eq]
        simp only [mass, β, integral_const_mul, integral_mul_left_eq_self]
        exact le_of_eq (congrArg _ (by field_simp; ring))
      _ ≤ _ := by gcongr; exact le_max_left ..
  · by_cases k : α (Z.real ξ * z) = 0
    · simpa [β, k, constIndicatorProfile] using indicator_nonneg (fun _ _ => zero_le_one) z
    · obtain ⟨x, y⟩ := support_subset o.nonneg l k
      rw [Z.pos_mul, Z.pos_real] at x y
      rw [constIndicatorProfile, indicator_of_mem (show z ∈ Z.pos ⁻¹' Ioo _ _ from ⟨by linarith, by linarith⟩)]
      exact inv_mul_le_one_of_le₀ ((l _).trans (slab_le_thickness p.le _)) p.le
  · rw [V]; gcongr; split_ifs with c
    exacts [variation_le_mass o _, var _ g u (by rwa [Nat.sub_add_cancel (not_lt.1 c)])]

theorem no_legs (pos : ∀ u, Z.pos (ι u) = Real.log (‖u.1‖ ^ 2)) : ∃ C > 0, ∀ (U : Set Z) (h ξ ℓ : ℝ), IsOpen U →
    (∀ z t, z * Z.real t ∈ U ↔ z ∈ U) → (∀ z g u, z * (g * ι u * g⁻¹) ∈ U ↔ z ∈ U) → 0 < h → ℓ ∈ Ioc 0 1 →
      E (U.indicator (constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ)))) ≤
        .ofReal (C * h * Real.exp ξ * Real.log (2 / ℓ) * mass (U.indicator (constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ))))) := by
  obtain ⟨C, c, le⟩ := H.le_tail 1
  refine ⟨60 * C, by positivity, fun U h ξ ℓ o real legs p ⟨q, l⟩ => ?_⟩
  obtain ⟨n, small, log⟩ := exists_two_pow (le_div_self two_pos.le q l)
  have O := isOpenProfile_cell (isOpenProfile_strip (Z := Z) p.le ξ (ξ + ℓ)) o
  have e : U.indicator (constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ))) = constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ) ∩ U) := by rw [constIndicatorProfile, indicator_indicator, inter_comm, constIndicatorProfile]
  rw [e] at O ⊢
  have M : mass (constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ) ∩ U)) = ℓ * (Zeros.haar Z).real {g | g.1 ∈ U} * h := by
    rw [mass, constIndicatorProfile, integral_indicator_const _ ((Z.measurable_pos measurableSet_Ioo).inter o.measurableSet), measureReal_def, volume_colours real]
    simp [q.le, measureReal_def]
  have S := (hasSum_geometric_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)).mul_left (3 * (ℓ * (Zeros.haar Z).real {g | g.1 ∈ U} * h))
  refine (le _ h ξ (n + 1) _ p O (slab_mono p.le fun z m => ⟨by linarith [m.1.1], by linarith [m.1.2]⟩) S.summable fun k g u near => ?_).trans ?_
  · have a := (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_half_le_self (z := u.1 - 1)
      (near.trans ((pow_le_of_le_one (by norm_num) (by norm_num) (by simp)).trans (by norm_num))))
    have b : |Z.pos (g * ι u * g⁻¹)| ≤ 3 / 4 * ℓ * 2⁻¹ ^ k := by
      grw [near, add_sub_cancel, Complex.log_re, pow_add, pow_succ, show (2⁻¹ : ℝ) ^ n ≤ ℓ / 2 by rw [← le_div_iff₀' (by positivity)] at small; simpa using small] at a
      rw [show Z.pos (g * ι u * g⁻¹) = 2 * Real.log ‖u.1‖ by simp [pos], abs_mul, abs_two]; linarith
    grw [variation_colours real (legs · g u) p.le, b]
    exact le_of_eq (by ring)
  · rw [S.tsum_eq, M]
    grw [← show (2 * n + 9) / 60 ≤ Real.log (2 / ℓ) by linarith [n.cast_nonneg (α := ℝ)]]
    exact le_of_eq (congrArg _ (by push_cast; ring))

variable [Linear Z]

theorem sum_le (b : ℝ) : ∃ C > 0, ∀ (I : Type) [Fintype I] (α : I → Z → ℝ) (h ξ V N : ℝ), 0 < h → 0 < V → 0 ≤ N → (∀ i, IsOpenProfile (α i)) →
    (∀ i, α i ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc (ξ - b) (ξ + b))) → ∑ i, mass (α i) ≤ h * V → (∀ u, ∑ i, variation (α i) u ≤ h * N * dist u 1) →
      ∑ i, E (α i) ≤ .ofReal (C * h ^ 2 * Real.exp ξ * V * Real.log (2 + N / V)) := by
  obtain ⟨C, c, le⟩ := H.le_tail b
  obtain ⟨K, k, modulus⟩ := exists_modulus Z
  obtain ⟨A, a, lip⟩ := Linear.lipschitz_units ι
  obtain ⟨j, J, -⟩ := exists_two_pow (x := A + 1) (by linarith)
  refine ⟨C * (6 * (2 * j + 3 + 2 * K)), by positivity, fun I _ α h ξ V N p v z o l m var => ?_⟩
  obtain ⟨n, small, log⟩ := exists_two_pow (le_add_of_nonneg_right (div_nonneg z v.le))
  have small : N * 2⁻¹ ^ n ≤ V := by grw [← div_le_one v, ← small, mul_div_right_comm]; gcongr; simp
  choose μ big sum using fun k : ℕ => modulus I α (h * N) (by positivity) o var (2⁻¹ ^ n * 2⁻¹ ^ k) (by positivity)
  have sum (k) : ∑ i, μ k i ≤ K * h * V * 2⁻¹ ^ k := by grw [sum, ← small]; exact le_of_eq (by ring)
  have μ0 (k i) : 0 ≤ μ k i := by simpa using big k i 1 (by simp)
  have G := (hasSum_geometric_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)).mul_left (K * h * V)
  have S (i) : Summable (μ · i) := G.summable.of_nonneg_of_le (μ0 · i) fun k => (Finset.single_le_sum (fun i _ => μ0 k i) (Finset.mem_univ i)).trans (sum k)
  refine (Finset.sum_le_sum fun i _ => le _ h ξ (n + j + 1) _ p (o i) (l i) (S i) fun k g u near => big k i _ ?_).trans ?_
  · grw [dist_conj, lip u (near.trans (pow_le_of_le_one (by norm_num) (by norm_num) (by simp))), near]
    calc _ = A / 2 * 2⁻¹ ^ j * (2⁻¹ ^ n * 2⁻¹ ^ k) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (le_trans (by gcongr; linarith) J)
  · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := mass_nonneg (o i).profile; have := tsum_nonneg (L := .unconditional _) (μ0 · i); positivity]
    grw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, m, hasSum_le sum (hasSum_sum fun i _ => (S i).hasSum) G,
      ← show (n + 1) / 6 ≤ Real.log (2 + N / V) by linarith]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [show 0 ≤ C * h ^ 2 * Real.exp ξ * V * n * (2 * j + 1 + 2 * K) by positivity]

theorem sum_le' (b : ℝ) (K : ℕ) : ∃ C > 0, ∀ (I : Type) [Fintype I] (α : I → Z → ℝ) (h ξ V N : ℝ), 0 < h → 0 < V → 2 ≤ N → (∀ i, IsOpenProfile (α i)) →
    (∀ i, α i ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc (ξ - b) (ξ + b))) → ∑ i, mass (α i) ≤ h * V → (∀ u, ∑ i, variation (α i) u ≤ h * (K * N * V) * dist u 1) →
      ∑ i, E (α i) ≤ .ofReal (C * h ^ 2 * Real.exp ξ * V * Real.log N) := by
  obtain ⟨C, c, le⟩ := H.sum_le b
  refine ⟨C * (K + 1), by positivity, fun I _ α h ξ V N p v n o l m var => ?_⟩
  have : (K : ℝ) + 1 ≤ N ^ K := by grw [← n]; exact_mod_cast K.lt_two_pow_self
  grw [le I α h ξ V _ p v (by positivity) o l m var, show 2 + K * N * V / V ≤ N ^ (K + 1) by rw [mul_div_cancel_right₀ _ v.ne', pow_succ]; nlinarith, Real.log_pow]
  exact le_of_eq (congrArg _ (by push_cast; ring))

theorem lipschitz_le (b : ℝ) : ∃ C > 0, ∀ (α : Z → ℝ) (h ξ V N : ℝ), 0 < h → 0 ≤ N → 0 ≤ α → α ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc (ξ - b) (ξ + b)) →
    volume.real (Function.support α) ≤ V → (∀ x y, |α x - α y| ≤ h * N * dist x y) →
      E α ≤ .ofReal (C * h ^ 2 * Real.exp ξ * V * Real.log (2 + N)) := by
  obtain ⟨C, c, le⟩ := H.sum_le' b 2
  refine ⟨C, c, fun α h ξ V N p n z l v lip => ?_⟩
  have o := isOpenProfile_of_le (LipschitzWith.of_dist_le' (f := α) lip).continuous.lowerSemicontinuous z p.le l
  have t : Continuous fun V => ENNReal.ofReal (C * h ^ 2 * Real.exp ξ * V * Real.log (2 + N)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine ge_of_tendsto (t.continuousWithinAt (s := Ioi V)) (eventually_nhdsWithin_of_forall fun W w => ?_)
  replace v := v.trans_lt w
  have w := measureReal_nonneg.trans_lt v
  refine le_trans (by simp) (le Unit (fun _ => α) h ξ W _ p w (by simpa) (fun _ => o) (fun _ => l) ?_ fun u => ?_) <;> rw [Fintype.sum_unique]
  · grw [mass, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := α.support) (by simp), ← v]
    exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (E := ℝ) ((measure_mono subset_closure).trans_lt o.compact.measure_lt_top)
      fun x _ => (abs_of_nonneg (z x)).trans_le ((l x).trans (slab_le_thickness p.le x)))
  · grw [variation_lipschitz o (by positivity) lip, v]
    push_cast; linarith [show 0 ≤ h * W * dist u 1 by positivity]

theorem cells_le (b : ℝ) : ∃ C > 0, ∀ (I : Type) [Fintype I] (U : I → Set Z) (B : Set Z) (ψ : Z → ℝ) (h ξ V N : ℝ), 0 < h → 0 < V → 0 ≤ N →
    IsFine B N U → Function.support ψ ⊆ B → IsOpenProfile ψ → ψ ≤ constIndicatorProfile h (Z.pos ⁻¹' Icc (ξ - b) (ξ + b)) → mass ψ ≤ h * V →
      (∀ u, variation ψ u ≤ h * N * dist u 1) → ∑ i, E ((U i).indicator ψ) ≤ .ofReal (C * h ^ 2 * Real.exp ξ * V * Real.log (2 + N / V)) := by
  obtain ⟨C, c, le⟩ := H.sum_le' b 5
  refine ⟨C, c, fun I _ U B ψ h ξ V N p v n f s o l m var => le I _ h ξ V _ p v (le_add_of_nonneg_right (by positivity))
    (fun i => isOpenProfile_cell o (f.isOpen i)) (fun i => (indicator_le_self' fun z _ => o.nonneg z).trans l) ((f.sum_mass_le o).trans m) fun u => ?_⟩
  grw [f.sum_variation_le n o (fun z => (l z).trans (slab_le_thickness p.le z)) s, var]
  field_simp; push_cast; linarith [show 0 ≤ V * dist u 1 by positivity]

theorem strip_cells_le : ∃ C > 0, ∀ (I : Type) [Fintype I] (U : I → Set Z) (χ : Z → ℝ) (h ξ ℓ N : ℝ), 0 < h → ℓ ∈ Ioc 0 1 → 1 ≤ N →
    IsFine (Z.pos ⁻¹' Ioo ξ (ξ + ℓ)) N U → (∀ z, χ z ∈ Icc 0 1) → (∀ x y, |χ x - χ y| ≤ N * dist x y) →
      ∑ i, E ((U i).indicator (χ * constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ)))) ≤ .ofReal (C * h ^ 2 * Real.exp ξ * ℓ * Real.log (2 * N / ℓ)) := by
  obtain ⟨C, c, le⟩ := H.sum_le' 1 5
  refine ⟨C, c, fun I _ U χ h ξ ℓ N p ⟨q, l⟩ n f m lip => ?_⟩
  have s := isOpenProfile_strip (Z := Z) p.le ξ (ξ + ℓ)
  have z : 0 ≤ χ * constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ)) := fun z => mul_nonneg (m z).1 (s.nonneg z)
  have a : χ * constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ)) ≤ _ := fun z => mul_le_of_le_one_left (s.nonneg z) (m z).2
  have b := a.trans (slab_mono (V := Z.pos ⁻¹' Icc (ξ - 1) (ξ + 1)) p.le fun z m => ⟨by linarith [m.1], by linarith [m.2]⟩)
  have o := isOpenProfile_of_le (by
    convert lowerSemicontinuous_indicator₂ ((LipschitzWith.of_dist_le' (f := χ) lip).continuous.mul_const h).lowerSemicontinuous (fun z => mul_nonneg (m z).1 p.le)
      ((isOpen_Ioo (a := ξ) (b := ξ + ℓ)).preimage Z.continuous_pos) using 1
    ext z; exact (indicator_mul_right ..).symm) z p.le b
  refine le I _ h ξ ℓ _ p q ((le_div_iff₀ q).2 (by linarith)) (fun i => isOpenProfile_cell o (f.isOpen i)) (fun i => (indicator_le_self' fun x _ => z x).trans b) ?_ fun u => ?_
  · grw [f.sum_mass_le o, Rules.mass_mono o.profile s.profile a, mass_strip (by linarith)]; simp [mul_comm]
  · grw [f.sum_variation_le (by linarith) o (fun z => (a z).trans (slab_le_thickness p.le z)) (support_subset z a), variation_mul s m lip, variation_strip p.le, mass_strip (by linarith)]
    calc _ = h * (4 + N * ℓ + 4 * N) * dist u 1 := by ring
      _ ≤ _ := by gcongr h * ?_ * _; field_simp; push_cast; nlinarith

theorem strip_le : ∃ C > 0, ∀ (χ : Z → ℝ) (h ξ ℓ N : ℝ), 0 < h → ℓ ∈ Ioc 0 1 → 1 ≤ N → (∀ z, χ z ∈ Icc 0 1) → (∀ x y, |χ x - χ y| ≤ N * dist x y) →
    E (χ * constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ℓ))) ≤ .ofReal (C * h ^ 2 * Real.exp ξ * ℓ * Real.log (2 * N / ℓ)) :=
  have ⟨C, c, le⟩ := H.strip_cells_le
  ⟨C, c, fun χ h ξ ℓ N p l n m lip => by
    simpa using le Unit (fun _ => univ) χ h ξ ℓ N p l n ⟨fun _ => isOpen_univ, Subsingleton.pairwise, by simp [edge]⟩ m lip⟩

end HasNoDiffusionPart
end FiniteCoverTheory
