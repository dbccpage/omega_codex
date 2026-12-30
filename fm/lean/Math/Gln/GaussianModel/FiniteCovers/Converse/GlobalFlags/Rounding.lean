import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.BandValues

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real Metric

variable {L : Lin} [World L] {Z Z' Y : Flow}

theorem exists_stairs {J : ℕ} {y : L.SubspaceFlag} {M : ℝ} (n : 0 < J) (p : 0 ≤ M) (mean : y.mean = 0) (c : y.In (Neutral ·)) (m : y.MomentLE M) :
    ∃ g y', IsStepFlag (3 * J) (2 * J ^ 2 + 1) g y' ∧ d2 y' y ^ 2 ≤ 2 * (1 + M) / J ^ 2 ∧ ∀ P, IsLat P → y.In P → y'.In P := by
  have J1 : (1 : ℝ) ≤ J := mod_cast n
  have J0 := one_pos.trans_le J1
  have s := score_round_of_nonneg (inv_pos.2 J0).le J
  have eq x : Flag.round (J : ℝ)⁻¹ J x = ⌊(J : ℝ) * max (min x J) (-J)⌋ / J := by simp [Flag.round, div_eq_inv_mul]
  have sc : (y.comp _ s).LawSupportedIn (Icc (-J) J) := y.lawSupportedIn_comp s measurableSet_Icc fun x => by
    refine ⟨?_, (round_mem (inv_pos.2 J0) ..).2.trans (by grind)⟩
    rw [eq, le_div_iff₀ J0]
    exact_mod_cast Int.le_floor.2 (by push_cast; nlinarith [le_max_right (min x J) (-J)] : ((-J * J : ℤ) : ℝ) ≤ J * max (min x J) (-J))
  have grid : (y.comp _ s).LawSupportedIn (range fun k : ℤ => k / (J : ℝ)) := y.lawSupportedIn_comp s (countable_range _).measurableSet fun x => ⟨_, (eq x).symm⟩
  have near : d2 (y.comp _ s) y ^ 2 ≤ 2 * (1 + M) / J ^ 2 := by
    have z : 0 ≤ᵐ[y.law] fun x : ℝ => x ^ 4 := .of_forall fun x => show 0 ≤ x ^ 4 by positivity
    have i : Integrable (fun x : ℝ => x ^ 4) y.law := ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal z).2 (lt_of_le_of_lt m ENNReal.ofReal_lt_top)⟩
    have k := (ENNReal.ofReal_le_ofReal_iff p).1 ((ofReal_integral_eq_lintegral_ofReal i z).trans_le m)
    rw [d2_comp_sq]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((((integrable_const 1).add i).const_mul 2).div_const ((J : ℝ) ^ 2))
      (.of_forall fun x => ?_)).trans ?_
    · have ⟨a, b⟩ := round_mem (inv_pos.2 J0) J x
      have c : |x| - J ≤ x ^ 2 / J := by rw [le_div_iff₀ J0, ← sq_abs]; linarith [sq_nonneg (|x| - J), mul_nonneg (abs_nonneg x) J0.le]
      have d : 0 ≤ x ^ 2 / J := by positivity
      have : |Flag.round (J : ℝ)⁻¹ J x - x| ≤ (1 + x ^ 2) / J := by
        rw [add_div, one_div]; generalize Flag.round _ _ _ = u, x ^ 2 / J = v, (J : ℝ)⁻¹ = t at a b c d; clear * - a b c d; grind
      dsimp only [Pi.add_apply]; grw [← sq_abs, this, div_pow]; gcongr; nlinarith [sq_nonneg (1 - x ^ 2)]
    rw [integral_div, integral_const_mul, integral_add' (integrable_const _) i]; grw [k]; simp
  have mem {P} (l : IsLat P) (h : y.In P) := h.comp l s
  generalize y.comp _ s = x at *
  have ⟨a, b⟩ : x.mean ∈ Icc (-J : ℝ) J := by simpa using sc.mean_mem
  have le {k : ℕ} (l : k ≤ 2 * J ^ 2 + 1) : (k : ℝ) / J ≤ 3 * J := by rw [div_le_iff₀ J0]; nlinarith [show (k : ℝ) ≤ 2 * J ^ 2 + 1 from mod_cast l]
  refine ⟨fun k => k / J - J - x.mean, x.shift (-x.mean), ⟨fun _ _ l => by gcongr,
    fun {k} l => ⟨by linarith [div_nonneg k.cast_nonneg J0.le], by linarith [le l]⟩, by simpa using (lawSupportedIn_Icc_iff.1 sc).1, ?_, fun k τ t => ?_, by simp,
    (mem (isLat_class _) c).shift _⟩, le_trans ?_ near, fun P l h => (mem l h).shift _⟩
  · rw [shift_apply, sub_neg_eq_add, sub_add_cancel]
    exact (lawSupportedIn_Icc_iff.1 sc).2 _ (by rw [gt_iff_lt, lt_sub_iff_add_lt, lt_div_iff₀ J0]; push_cast; linarith)
  · simp only [shift_apply]
    refine grid.step_eq (forall_mem_range.2 fun i => ⟨fun l => ?_, fun l => by linarith [t.2]⟩)
    have : (k : ℝ) < i + J * J := by have := (div_lt_iff₀ J0).1 (by linarith [t.1] : (k : ℝ) / J < i / J + J); rwa [add_mul, div_mul_cancel₀ _ J0.ne'] at this
    replace this : ((k + 1 : ℕ) : ℝ) ≤ i + J * J := mod_cast Int.add_one_le_of_lt (mod_cast this : (k : ℤ) < i + J * J)
    grw [this, add_div, mul_div_cancel_right₀ _ J0.ne']; linarith
  simp only [d2_sq, norm_shift_sq, pair_shift_left, mean, rk_top, Nat.card_unique, Nat.cast_one]; linarith [sq_nonneg x.mean]

theorem Board.volume_bad (B : Board L Y) {N ε ρ : ℝ} (f : IsFine (Y.pos ⁻¹' Icc B.a B.b) N B.U) (n : 0 ≤ N) (e : 0 ≤ ε) (p : 0 < ρ) :
    volume.real (B.bad ε ρ) ≤ ε + ε + N * (2 * ρ) := by
  have : B.bad ε ρ ⊆ Y.pos ⁻¹' Icc (B.a - ε) B.a ∪ Y.pos ⁻¹' Icc B.b (B.b + ε) ∪ Y.pos ⁻¹' Icc B.a B.b ∩ edge B.U (2 * ρ) := fun z m =>
    (le_total (Y.pos z) B.a).elim (fun l => .inl (.inl ⟨m.1.1, l⟩)) fun a => (le_total B.b (Y.pos z)).elim (fun l => .inl (.inr ⟨l, m.1.2⟩)) fun b =>
      .inr ⟨⟨a, b⟩, fun i s => (mem_thickening_iff.1 (cthickening_subset_thickening' (by positivity) (lt_two_mul_self p) _ (mem_iInter.1 m.2 i))).elim
        fun _ k => k.1 (s (mem_ball'.2 k.2))⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  grw [this, measure_union_le, measure_union_le, f.le _ (by positivity), Y.volume_preimage_pos measurableSet_Icc, Y.volume_preimage_pos measurableSet_Icc,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add e e]
  simp

variable [Sheaves L] [Places L] {S : Scene L Z} {q : Onto Z Z'} {r : Onto Z Y} {j : ℕ} {H : Subgroup GalQ} {o μ : ℝ} {m : Z → L.SubspaceFlag}

theorem fine_shift (f : S.Fine q j H o m) (t : ℝ) : S.Fine q j H (o - t) fun ζ => m (ζ * Z.real t) := by
  obtain ⟨e, i, l, k⟩ := f.steady
  exact ⟨by simpa only [mul_assoc, ← Z.real_add, sub_add_cancel] using f.marking, f.tame, fun _ => f.const _, _, i.comp_mul_right (Z.real t),
    by rwa [integral_mul_right_eq_self], fun ζ u a b => by simpa only [mul_assoc, Z.real_comm t u] using k (ζ * Z.real t) u a b⟩

theorem marked_of_fine (f : S.Fine q j H o m) : Marked m := by simpa using f.marking.marked.translate (Z.real o)⁻¹

theorem exists_board (c : S.IsCompositum q j H r) (f : S.Fine q j H o m) (big : 3 ≤ j) (len : 2 * log j ∈ Icc (1 : ℝ) j) (p : 0 < μ)
    (narrow : 3 * j ^ 6 * μ * (2 * log j) < 1 / 2) : ∃ B : Board L Y, B.b - B.a = 2 * log j ∧ B.b = log j - o ∧ B.β = 3 * j ^ 6 ∧ B.μ = μ ∧
      B.N = 2 * (j ^ 6) ^ 2 + 1 ∧ IsCells (fun ψ => S.c.energy (ψ ∘ r)) B.a B.b (2 * j) B.U ∧ (∀ P, IsLat P → (∀ ζ, (m ζ).In P) → ∀ i, (B.mark i).In P) ∧
        ∫ ζ, d2 (B.marking r ζ) (m ζ) ≤ 2 * log j / j ^ 5 + exp (-√j) := by
  have j3 : (3 : ℝ) ≤ j := mod_cast big
  have sub : log j - o - (-log j - o) = 2 * log j := by ring
  obtain ⟨I, _, U, u⟩ := c.cells (k := 2 * j) (sub ▸ len) (by linarith)
  have pick i : ∃ ζ, ∀ y ∈ U i, dist y (r ζ)⁻¹ ≤ exp (-(2 * j)) := (U i).eq_empty_or_nonempty.elim (by simp +contextual) fun ⟨x, k⟩ =>
    (r.surjective x⁻¹).imp fun ζ e y m => by simpa only [e, inv_inv] using u.small i y m x k
  choose ζ near using pick
  have stairs ζ := exists_stairs (J := j ^ 6) (y := m ζ) (by positivity) j.cast_nonneg (by simpa using f.marking.mean_eq (ζ * (Z.real o)⁻¹))
    (by simpa using f.marking.neutral (ζ * (Z.real o)⁻¹)) (by simpa using f.marking.moment (ζ * (Z.real o)⁻¹))
  choose g y st close mem using stairs
  let B : Board L Y := ⟨I, U, fun i => y (ζ i), -log j - o, log j - o, 3 * j ^ 6, μ, 2 * (j ^ 6) ^ 2 + 1, fun i => g (ζ i), fun i => mod_cast st _,
    sub ▸ len.1, by positivity, p, by rwa [sub], u.isOpen, u.disjoint, u.subset, u.full⟩
  refine ⟨B, sub, rfl, rfl, rfl, rfl, u, fun P l k i => mem _ P l (k _), ?_⟩
  obtain ⟨e, i, l, k⟩ := f.steady
  have op := isOpenProfile_slab_preimage_Ioo (Z := Z) (h := ((j : ℝ) ^ 5)⁻¹) (by positivity) (o - log j) (o + log j)
  refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (op.profile.integrable.add i) ?_).trans ?_
  swap
  · rw [integral_add' op.profile.integrable i, ← Rules.mass, Values.mass_constIndicatorProfile_preimage _ measurableSet_Ioo, volume_real_Ioo_of_le (by linarith [len.1])]
    exact add_le_add (le_of_eq (by ring)) l
  filter_upwards [((Measure.measurePreserving_inv _).comp r.measurePreserving).quasiMeasurePreserving.ae u.full] with x full
  simp only [Function.comp_apply, Y.pos_inv, r.pos_hom] at full
  obtain ⟨i, a, b⟩ | ⟨a, b⟩ := B.markAt_cases (r x)⁻¹ <;> rw [Board.marking, b]
  · have d : dist (r (x⁻¹ * ζ i)) 1 ≤ exp (-(2 * j)) := by rw [← dist_mul_right _ _ (r (ζ i))⁻¹]; simpa using near i _ a
    have ⟨d', h⟩ := c.near (d.trans_lt (exp_lt_one_iff.2 (by linarith)))
    refine (d2_triangle _ (m (ζ i)) _).trans (add_le_add ?_ ?_)
    · have := u.subset i a
      rw [mem_preimage, Y.pos_inv, r.pos_hom] at this
      rw [constIndicatorProfile, indicator_of_mem (by constructor <;> linarith [this.1, this.2])]
      exact le_of_sq_le_sq ((close _).trans (by push_cast; field_simp; nlinarith)) (by positivity)
    simpa using k x _ (d'.trans (by grw [d, show (j : ℝ) * exp (-(2 * j)) ≤ exp j * exp (-(2 * j)) by gcongr; linarith [add_one_le_exp j], ← exp_add]; ring_nf; rfl)) h
  rw [show m x = 0 from by_contra fun n => (full (by
    have := f.marking.support (ζ := x * (Z.real o)⁻¹) (by simpa); rw [Z.pos_mul, Z.pos_inv, Z.pos_real, abs_le] at this
    constructor <;> linarith)).elim a]
  simpa using add_nonneg (op.profile.1 x) ((d2_nonneg ..).trans (k x 1 (by simp [exp_nonneg]) (by simp)))

end FiniteCoverTheory.Converse.Global
