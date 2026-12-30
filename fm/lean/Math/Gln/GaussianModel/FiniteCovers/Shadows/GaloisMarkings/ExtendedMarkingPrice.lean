import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.CoherenceBound
import Gln.GaussianModel.FiniteCovers.Shadows.Defs

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set
open scoped ENNReal Classical
variable {L L₁ L₂ : Lin} [World L] [World L₁] [World L₂] {𝒰 : Ultrafilter ℕ} {Γ : Passage L L₁ L₂ 𝒰} {A : L₂.SubspaceFlag} {Z : Flow} {ι : Type}
  {W V : Loads Z ι} {m : ι → Z → L.SubspaceFlag} {C δ : ℝ} {s : Finset ι}

def rest (W : Loads Z ι) (s : Finset ι) : Loads Z ι := { W with
  index := W.index \ s, leStrengthBoundPrice ζ := (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => W.nonneg ..).trans (W.leStrengthBoundPrice ζ) }

theorem zero_off {κ : Z → ℝ} (h : ∀ {ζ}, κ ζ ≠ 0 → |Z.pos ζ| ≤ C) : ∀ ζ ∉ zone Z (C + 1), κ ζ = 0 :=
  fun _ => not_imp_comm.1 fun n => abs_lt.1 ((h n).trans_lt (lt_add_one _))

variable (h : W.IsBoundedGaloisMarkingPrice s C δ m)
include h

theorem price_extendedMarking_const_nonneg : 0 ≤ C := (Nat.cast_nonneg _).trans h.card

theorem galois_rest : IsGalois (rest W s) m (C + 1) C := ⟨h.1, price_extendedMarking_const_nonneg h, fun i j => h.continuous i (Finset.sdiff_subset j),
  fun i j => (Finset.mem_sdiff.1 j).elim (h.continuous_κ i), fun _ j => zero_off ((Finset.mem_sdiff.1 j).elim h.support)⟩

theorem sum_split (v : W.Varies s C V) (f : (Z → ℝ) → ι → ℝ) :
    ∑ i ∈ V.index, f (V.κ i) i = ∑ i ∈ W.index \ s, f (W.κ i) i + ∑ i ∈ s, f (V.κ i) i := by
  rw [v.index, ← Finset.sum_sdiff h.subset, add_left_inj]; exact Finset.sum_congr rfl fun i j => by rw [(Finset.mem_sdiff.1 j).elim v.same]

theorem sum_le {κ : ι → ℝ} (l : ∀ i ∈ s, κ i ≤ C) (ζ) : ∑ i ∈ W.index \ s, W.κ i ζ + ∑ i ∈ s, κ i ≤ (1 + C ^ 2) * min (√(δ * W.price)) (δ * W.price) := by
  have p := h.price ζ; have c := price_extendedMarking_const_nonneg h
  rw [← Finset.sum_sdiff_eq_sub h.subset] at p
  have n : 0 ≤ ∑ i ∈ W.index \ s, W.κ i ζ := Finset.sum_nonneg fun _ _ => W.nonneg ..
  have k {j} (l : j ≤ 8) := (pow_le_pow_right₀ (le_add_of_nonneg_left n) l).trans p
  grw [← le_min (Real.le_sqrt_of_sq_le (k (by simp))) ((pow_one _).ge.trans (k (by simp))), s.sum_le_card_nsmul _ _ l, nsmul_eq_mul, h.card]
  nlinarith [mul_nonneg n (sq_nonneg C)]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z) (v : W.Varies s C V)
include v

theorem burden_le (z) : T.burden V z ≤ (1 + C ^ 2) * √(δ * W.price) * (8 * C + 4) :=
  T.burden_le V z (price_extendedMarking_const_nonneg h) (fun ζ => (sum_split h v fun κ _ => κ ζ).trans_le ((sum_le h (fun _ => v.le ζ) ζ).trans (by grw [min_le_left])))
    fun i j ζ n => if k : i ∈ s then v.support k n else h.support (v.index ▸ j) k (v.same (v.index ▸ j) k ▸ n)

theorem height_le (p : 0 < δ) (z) : (T.mixed V m (Z.pos z) z).height ≤ .ofReal (((1 + C ^ 2) * (8 * C + 4) * √(C + 1)) ^ 2 / 4 * δ) := by
  have r := W.price_pos; have b := T.burden_nonneg V z
  rw [ENNReal.le_ofReal_iff_toReal_le (T.isAverage V h.bddFlags ..).finite (by positivity)]
  have := T.weigh_nonneg V z (f := (‖m · ·‖)) fun _ _ _ _ => Flag.norm_nonneg _
  grw [T.height_mixed_le V h.bddFlags, v.price, T.weigh_le V z (fun i => (h.bddFlags i).norm) fun i _ ζ _ => norm_mark_le h.1 (price_extendedMarking_const_nonneg h) i ζ,
    burden_le h T v]
  simp only [mul_pow, Real.sq_sqrt (mul_pos p r).le, sub_self, Real.exp_zero]; refine le_of_eq ?_; field_simp

theorem gain_split (t z y) : T.gain V m t z y = T.gain (rest W s) m t z y + ∑ i ∈ s, T.respond (V.κ i) (m i) t z y := by
  simp only [Frobenius.gain, sum_split h v fun κ i => T.respond κ (m i) t z y, v.price, rest]; ring

theorem le_gain_rest (t z) : ‖T.mixed (rest W s) m t z‖ ^ 2 - (C * (C * √(C + 1) * (8 * C + 4))) ^ 2 ≤
    2 * T.gain (rest W s) m t z (T.mixed V m t z) - ‖T.mixed V m t z‖ ^ 2 := by
  have c := price_extendedMarking_const_nonneg h
  have a := T.isAverage V h.bddFlags t z; have x := T.isAverage (rest W s) h.bddFlags t z
  set A := T.mixed V m t z; set X := T.mixed (rest W s) m t z
  have e := gain_split h T v t z
  have d := d2_nonneg A X
  have l : ∑ i ∈ s, (T.respond (V.κ i) (m i) t z A - T.respond (V.κ i) (m i) t z X) ≤ s.card • (C * √(C + 1) * (8 * C + 4) * d2 A X) :=
    s.sum_le_card_nsmul _ _ fun i j => (le_of_abs_le (T.abs_respond_sub_right (V.confined i) (V.nonneg i) (h.bddFlags i) t z A X)).trans <|
      mul_le_mul_of_nonneg_right (T.total_le (fun ζ => (abs_of_nonneg (mul_nonneg (V.nonneg ..) (Flag.norm_nonneg _))).trans_le
        (mul_le_mul (v.le ζ j) (norm_mark_le h.1 c ..) (Flag.norm_nonneg _) c)) c (fun _ n => v.support j (left_ne_zero_of_mul n)) z) d
  grw [Finset.sum_sub_distrib, nsmul_eq_mul, h.card] at l
  linarith [a.net_le x.finite, a.eq, x.eq, e A, e X, sq_nonneg (C * (C * √(C + 1) * (8 * C + 4)) - d2 A X)]

variable {T} [Sheaves L₂] [Places L₂] {P : Probe L₂ Z} {z : ℕ → Z} [Values T]

theorem net_add_le (F : Follows Γ T z (C + 1) P) (small : (1 + C ^ 2) * δ ≤ 1) (f : A.height ≠ ∞) :
    Γ.net A (rest W s) m P + 2 * ∑ i ∈ s, Γ.respond P (V.κ i) (m i) A ≤ T.remoteBandCoherence V m := by
  have c := price_extendedMarking_const_nonneg h; have a := A.norm_nonneg; have o := jordan_zone (Z := Z) (C + 1); have n := norm_mark_le h.1 c
  refine (le_at_zero (f := fun ε => (√(T.remoteBandCoherence V m) + s.card • (ε * √(C + 1))) ^ 2 + 2 * s.card • (ε * (√(C + 1) * ‖A‖))) (by fun_prop)
    fun ε e => ?_).trans_eq (by simp [T.remoteBandCoherence_nonneg V h.1])
  choose g _ near cont int using fun i => (V.confined i).integrable_volume.exists_hasCompactSupport_integral_sub_le e
  let κ (i) := (zone Z (C + 1)).indicator fun ζ => max 0 (min C (g i ζ))
  have mem (i ζ) : κ i ζ ∈ Icc 0 C := by simp only [κ, indicator_apply]; split <;> simp [c]
  have conf (i) : Confined (κ i) := ⟨⟨.indicator (by fun_prop) o.1, C, fun ζ => (abs_of_nonneg (mem i ζ).1).trans_le (mem i ζ).2⟩, C + 1,
    fun ζ h => (abs_lt.2 (mem_of_indicator_ne_zero h :)).le⟩
  have dif (i) := ((conf i).sub (V.confined i)).abs
  have near (i) (j : i ∈ s) : ∫ ζ, |κ i ζ - V.κ i ζ| ≤ ε :=
    (integral_mono (dif i).integrable_volume ((V.confined i).integrable_volume.sub' (int i)).norm fun ζ => by
      have a := V.nonneg i ζ; have b := v.le ζ j; have c := zero_off (v.support j) ζ
      simp only [κ, indicator_apply, Real.norm_eq_abs]; clear * - a b c; grind).trans (near i)
  have split (f : (Z → ℝ) → ι → ℝ) : ∑ i ∈ W.index, f (s.piecewise κ W.κ i) i = ∑ i ∈ W.index \ s, f (W.κ i) i + ∑ i ∈ s, f (κ i) i := by
    rw [← Finset.sum_sdiff h.subset]; congr 1 <;> exact Finset.sum_congr rfl (by simp +contextual)
  let U : Loads Z ι := { W with
    κ := s.piecewise κ W.κ, confined i := by by_cases j : i ∈ s <;> simp [j, conf, W.confined]
    nonneg i ζ := by by_cases j : i ∈ s <;> simp [j, (mem i ζ).1, W.nonneg]
    leStrengthBoundPrice ζ := (split fun κ _ => κ ζ).trans_le <| (sum_le h (fun i _ => (mem i ζ).2) ζ).trans <| by
      have := W.price_pos; grw [min_le_right, ← mul_assoc, small, one_mul] }
  have main := F.net_le (W := U) ⟨h.1, c, h.continuous, fun i k => ?_, fun i k ζ z => ?_⟩ f
  rotate_left
  · by_cases j : i ∈ s
    · simp only [U, s.piecewise_eq_of_mem _ _ j]
      exact (measure_eq_zero_iff_ae_notMem.1 (null_frontier_iff.2 o.2)).mono fun ζ => ContinuousOn.continuousAt_indicator (by fun_prop)
    · simpa [U, j] using h.continuous_κ i k j
  · by_cases j : i ∈ s
    · simp only [U, s.piecewise_eq_of_mem _ _ j, κ, indicator_of_notMem z]
    · simpa [U, j] using zero_off (h.support k j) ζ z
  have l : √(T.remoteBandCoherence U m) ≤ √(T.remoteBandCoherence V m) + s.card • (ε * √(C + 1)) := by
    grw [sqrt_remoteBandCoherence_loads (W := U) h.1 v.index v.price, ← Finset.sum_subset (s₂ := U.index) h.subset fun i k j => by simp [U, j, v.same k j]]
    refine add_le_add le_rfl (s.sum_le_card_nsmul _ _ fun i j => ?_)
    simp only [U, s.piecewise_eq_of_mem _ _ j]; grw [← near i j, ← integral_mul_const]
    exact integral_mono ((dif i).mul (h.bddFlags i).norm).integrable_volume ((dif i).integrable_volume.mul_const _) fun ζ =>
      mul_le_mul_of_nonneg_left (n i ζ) (abs_nonneg _)
  have l' : ∑ i ∈ s, (Γ.respond P (V.κ i) (m i) A - Γ.respond P (κ i) (m i) A) ≤ s.card • (ε * (√(C + 1) * ‖A‖)) := s.sum_le_card_nsmul _ _ fun i j => by
    have := h.bddFlags i
    have r {κ} (b : Confined κ) : Integrable (fun v => κ (P.ζ v) * response v (order P.J v) (Γ.up (m i (P.ζ v))) A) P.μ :=
      ((b.1.comp P.measurable).mul (by fun_prop)).integrable
    grw [← near i j, ← setIntegral_le_integral (s := zone Z (C + 1)) (dif i).integrable_volume (.of_forall fun _ => abs_nonneg _), ← F.integral (dif i).1.1,
      ← integral_mul_const, Passage.respond, Passage.respond, ← integral_sub (r (V.confined i)) (r (conf i))]
    refine integral_mono ((r (V.confined i)).sub (r (conf i))) (((dif i).1.comp P.measurable).integrable.mul_const _) fun v => le_of_abs_le ?_
    grw [← sub_mul, abs_mul, abs_rampPairing_le, Γ.norm_up, n, abs_sub_comm]
  rw [Finset.sum_sub_distrib] at l'
  grw [(Real.sqrt_le_iff.1 l).2] at main
  simp only [Passage.net, U, split fun κ i => Γ.respond P κ (m i) A, rest] at main ⊢; linarith

end FiniteCoverTheory.Shadows.Principle
