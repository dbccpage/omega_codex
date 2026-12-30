import Gln.GaussianModel.FiniteCovers.Probes.LeadingTerm
import Gln.GaussianModel.FiniteCovers.Probes.Average
import Gln.GaussianModel.FiniteCovers.Probes.Basic
import Gln.GaussianModel.Foundations.Existence.Flags.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Filter Topology Real

theorem integral_le_of_sums {g : ℝ → ℝ} {b ε : ℝ} (i : Integrable g) (p : 0 < b) (h : ∀ s K, ∑ k ∈ Finset.range K, g (s + k * b) ≤ ε) :
    ∫ t, g t ≤ b * ε := by
  have up : Tendsto (fun K : ℕ => K * b) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const p
  refine le_of_tendsto' (intervalIntegral_tendsto_integral i (tendsto_neg_atTop_atBot.comp up) up) fun K => ?_
  have j (k : ℕ) : Integrable fun s => g (s + k * b) := i.comp_add_right _
  calc _ = ∑ k ∈ Finset.range (2 * K), ∫ t in (-(K * b) + k * b)..(-(K * b) + (k + 1 : ℕ) * b), g t := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => -(K * b) + k * b) fun _ _ => i.intervalIntegrable]; congr 1 <;> simp; ring
    _ = ∫ s in -(K * b)..-(K * b) + b, ∑ k ∈ Finset.range (2 * K), g (s + k * b) := by
        rw [intervalIntegral.integral_finsetSum fun k _ => (j k).intervalIntegrable]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_comp_add_right]; congr 1; push_cast; ring
    _ ≤ ∫ _ in -(K * b)..-(K * b) + b, ε :=
        intervalIntegral.integral_mono (by linarith) (integrable_finsetSum _ fun k _ => j k).intervalIntegrable (by simp) fun s => h s _
    _ = _ := by simp

section
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  (f : Flag.Map α β) (V : GaussianFoundations.Flag β) (A : GaussianFoundations.Flag α) {x y : GaussianFoundations.Flag α} {b ε : ℝ}

def excess (X : α) : ℝ := V.meanOn (f X) - A.meanOn X

def weave (x y : GaussianFoundations.Flag α) (b s : ℝ) (i : ℕ) : α := (if i % 2 = 0 then y else x) (s + (i / 2 : ℕ) * b)

theorem antitone_weave (l : x ≤ y) (u : y ≤ x.shift b) (s) : Antitone (weave x y b s) := antitone_nat_of_succ_le fun i => by
  obtain e | e := i.mod_two_eq_zero_or_one
  · simpa [weave, e, show (i + 1) % 2 = 1 by omega, show (i + 1) / 2 = i / 2 by omega] using l _
  · simp only [weave, e, show (i + 1) % 2 = 0 by omega, show (i + 1) / 2 = i / 2 + 1 by omega, ite_true, one_ne_zero, ite_false]
    exact (u _).trans ((shift_apply ..).trans_le (step_le _ (by push_cast; linarith)))

theorem sub_le_of_weave (m : V.mean = A.mean) (p : 0 < b)
    (h : ∀ (s : ℚ) (K), ∑ i ∈ Finset.range K, |excess f V A (weave x y b s i) - excess f V A (weave x y b s (i + 1))| ≤ ε) :
    pair V (y.map f) - pair A y - (pair V (x.map f) - pair A x) ≤ b * ε := by
  have i (x : GaussianFoundations.Flag α) : Integrates (fun t => excess f V A (x t)) (pair V (x.map f) - pair A x) :=
    ((integrates_pair V (x.map f)).sub (integrates_pair A x)).congr (by simp [excess, m]) rfl
  rw [← ((i y).sub (i x)).eq]
  refine integral_le_of_sums ((i y).sub (i x)).integrable p fun s K => ?_
  obtain ⟨u, -, lt, lim⟩ := exists_seq_rat_strictMono_tendsto s
  have c (x : GaussianFoundations.Flag α) (a : ℝ) : Tendsto (fun n => excess f V A (x (u n + a))) atTop (𝓝 (excess f V A (x (s + a)))) :=
    (Continuous.tendsto (by unfold excess; fun_prop) _).comp ((x.tendsto_left _).comp
      (tendsto_nhdsWithin_iff.2 ⟨lim.add_const a, .of_forall fun n => by simpa using (lt n).le⟩))
  refine le_of_tendsto' (tendsto_finsetSum _ fun k _ => (c y _).sub (c x _)) fun n => le_trans ?_ (h (u n) (2 * K))
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add_one, Finset.sum_range_succ, Finset.sum_range_succ]
    refine le_add_of_le_of_nonneg (add_le_add ih ?_) (abs_nonneg _)
    simpa [weave, show (2 * K + 1) / 2 = K by omega] using le_abs_self (excess f V A (y (u n + K * b)) - excess f V A (x (u n + K * b)))

theorem dist_clamp_le (x y : GaussianFoundations.Flag α) (p : 0 < b) : dist y (y ⊓ x.shift b ⊔ x.shift (-b)) ≤ 2 * (d2 x y ^ 2 / b) := by
  have tail (x y : GaussianFoundations.Flag α) : ∫ t, exc (x (t + b)) (y t) ≤ d2 x y ^ 2 / b := by
    rw [(integrates_excess_shift x y b).eq, d2_sq_eq_integral, ← integral_div]
    exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) ((memLp_sub x y).integrable_sq.div_const b)
      (.of_forall fun q => max_le (by rw [le_div_iff₀ p]; nlinarith [sq_nonneg (q.1 - q.2 - b)]) (by positivity))
  have i : Integrates (fun t => exc (y t) (x (t - b))) (∫ t, exc (y (t + b)) (x t)) :=
    ⟨by simpa using (integrates_excess_shift y x b).integrable.comp_sub_right b, by rw [← integral_add_right_eq_self _ b]; simp⟩
  refine ((integrates_dist _ _).le (i.add ⟨(integrates_excess_shift x y b).integrable, rfl⟩) fun t => ?_).trans
    (by have := tail y x; rw [d2_comm] at this; linarith [tail x y])
  simp only [Flag.sup_apply, Flag.inf_apply, shift_apply, sub_neg_eq_add, dist_eq_excess_add_excess]
  refine add_le_add ((excess_mono₃ le_rfl le_sup_left).trans (by simp [excess_eq_rank_sub_rank_inf₂])) ((excess_sup_le₂ ..).trans ?_)
  rw [excess_eq_zero₂.2 inf_le_left, zero_add]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

theorem exists_lipschitz : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η Q R b : ℝ⦄ ⦃x x' : L.SubspaceFlag⦄, M.Probed w β ξ η Q R → R * Q ^ C ≤ exp ξ →
    x.In P.ConstW → x'.In P.ConstW → 0 < b → ∀ᶠ y in P.c.generic,
      pair (M.on w β) (x'.map (jet _)) - pair (M.avg y) x' - (pair (M.on w β) (x.map (jet _)) - pair (M.avg y) x) ≤
        2 * b * (C * (w * η + (1 + mass M.ψ) ^ 2 / w)) + 4 * mass M.ψ * (d2 x x' ^ 2 / b) := by
  refine P.leading.imp fun C lead M w β ξ η Q R b x x' probed far c c' p => ?_
  have lat : IsLat P.ConstW := ⟨⟨Class.bot _, Class.bot _⟩, ⟨Class.top _, Class.top _⟩, fun a b => ⟨Class.inf _ a.1 b.1, Class.inf _ a.2 b.2⟩,
    fun a b => ⟨Class.sup _ a.1 b.1, Class.sup _ a.2 b.2⟩⟩
  have chain {W : ℕ → L.Sub Unit} (a : Antitone W) (c : ∀ i, P.ConstW (W i)) (K : ℕ) : ∀ᶠ y in P.c.generic,
      ∑ i ∈ Finset.range K, |excess (jet _) (M.on w β) (M.avg y) (W i) - excess (jet _) (M.on w β) (M.avg y) (W (i + 1))| ≤
        C * (w * η + (1 + mass M.ψ) ^ 2 / w) := by
    filter_upwards [lead probed far (W := fun i => if i = 0 then ⊥ else if i ≤ K + 1 then W (K + 1 - i) else ⊤) (n := K + 2)
      (fun i j l => by dsimp only; split_ifs <;> first | omega | simp | exact a (by omega)) (by simp) (by simp)
      fun i => by split_ifs; exacts [lat.bot, c _, lat.top]] with y h
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
    refine le_trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (abs_nonneg _)) (abs_nonneg _)) h
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_le_sum fun i m => le_of_eq ?_
    rw [Finset.mem_range] at m
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show K + 1 - (i + 1 + 1) = K - 1 - i by omega,
      show K + 1 - (i + 1) = K - 1 - i + 1 by omega, excess, excess, sub_sub_sub_comm]
  set z := x' ⊓ x.shift b ⊔ x.shift (-b)
  have cz : z.In P.ConstW := (c'.inf (c.shift b) lat).sup (c.shift _) lat
  have anti := antitone_weave (x := x.shift (-b)) (y := z) (b := 2 * b) le_sup_right
    (sup_le (inf_le_right.trans_eq (by rw [shift_shift]; congr 1; ring)) (le_shift _ (by positivity)))
  filter_upwards [eventually_countable_forall.2 fun s : ℚ => eventually_countable_forall.2 (chain (anti s) fun i => by
    unfold weave; split_ifs; exacts [cz _, c.shift _ _]), M.mean_avg, M.law_avg] with y h mean law
  have m := (probed.free.mean_on probed.probe.pos).trans mean.symm
  have μ : 0 ≤ mass M.ψ := integral_nonneg M.profile.nonneg
  have main := sub_le_of_weave _ _ _ m (by positivity) h
  rw [map_shift, pair_shift_right, pair_shift_right, m] at main
  have spec : dist (x'.map (jet (P.K w β))) (z.map (jet _)) ≤ dist x' z := by
    have f := P.fibred (w := w) probed.free.profile (by linarith [probed.free.width])
    rw [← f.cellFlag_const, ← f.cellFlag_const, f.dist_cellFlag (.const fun t => (c' t).2) (.const fun t => (cz t).2), meanOver_const probed.probe.pos]
  have u := (abs_le.1 (Existence.Flags.abs_pair_sub ((M.on_lawSupportedIn_Icc w β).mono (Icc_subset_Icc_right μ)) (x'.map (jet _)) (z.map (jet _)))).2
  have v := (abs_le.1 (Existence.Flags.abs_pair_sub (z := M.avg y) (LawSupportedIn.mono (by rw [LawSupportedIn, law]; exact M.ae_law) (Icc_subset_Icc_right μ)) x' z)).1
  simp only [Flag.pair_comm _ (M.on w β), Flag.pair_comm _ (M.avg y)] at u v
  linarith [mul_le_mul_of_nonneg_left spec μ, mul_le_mul_of_nonneg_left (dist_clamp_le x x' p) μ]

end FiniteCoverTheory.Isolation.Dither
