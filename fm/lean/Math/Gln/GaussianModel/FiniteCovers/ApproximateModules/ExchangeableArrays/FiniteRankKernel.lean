import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.KernelStability

noncomputable section
namespace FiniteCoverTheory.ApproximateModules.Arrays
open Finset Function MeasureTheory Filter Topology
open scoped BigOperators

variable {μ : Measure Arr} [IsProbabilityMeasure μ] {ε : ℝ} {p : ℝ → ℝ}

def Sample.first (n : ℕ) : Sample := ⟨n + 1, Fin.val, Fin.val_injective⟩

theorem Stable.exists_limit (h : Stable μ p) : ∃ (P : Arr → ℕ → ℕ → ℝ) (t : ℕ → Sample), Measurable P ∧ (∀ j, j < (t j).n) ∧
    ∀ {f} (i : Injective f), ∀ᵐ ω ∂μ, Tendsto (fun j => ((t j).map i).ker p ω) atTop (𝓝 (P ω)) := by
  choose N h using fun j : ℕ => h ((1 / 2) ^ j) (by positivity)
  obtain ⟨φ, mono, big⟩ := extraction_forall_of_eventually fun j => eventually_ge_atTop (N j)
  let t j := Sample.first (φ j)
  replace big j : N j < (t j).n := Nat.lt_succ_of_le (big j)
  have key (s : ℕ → Sample) (l : ∀ j, N j < (s j).n) (i k) : ∀ᵐ ω ∂μ, Summable fun j => dist ((t j).ker p ω i k) ((s j).ker p ω i k) := by
    refine summable_norm_of_tsum_eLpNorm_ne_top (f := fun j ω => (t j).ker p ω i k - (s j).ker p ω i k) le_rfl
      (ne_top_of_le_ne_top summable_geometric_two.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => ?_))
    rw [eLpNorm_one_eq_lintegral_enorm (by fun_prop), ← ofReal_integral_norm_eq_lintegral_enorm integrable]
    exact ENNReal.ofReal_le_ofReal (h j _ _ (big j) (l j) i k)
  refine ⟨fun ω i k => limUnder atTop fun j => (t j).ker p ω i k, t, ?_, fun j => Nat.lt_succ_of_le (mono.id_le j), fun inj => ?_⟩
  · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
      (StronglyMeasurable.limUnder fun j => ((t j).continuous_ker p i k).stronglyMeasurable).measurable
  simp only [tendsto_pi_nhds, ae_all_iff]; intro i k
  filter_upwards [key (fun j => t (j + 1)) (fun j => (big j).trans (Nat.succ_lt_succ (mono j.lt_succ_self))) i k,
    key (fun j => (t j).map inj) big i k] with ω a b
  exact (cauchySeq_of_summable_dist a).tendsto_limUnder.congr_dist b.tendsto_atTop_zero

theorem Stable.small (h : Stable μ p) (x : Exchangeable μ) (e0 : 0 < ε) (one : ∀ x, |p x| ≤ 1) (low : ∀ x, |p x * x| ≤ ε) :
    ∃ N, ∀ s : Sample, N < s.n → ∫ ω, |s.ker p ω 0 1| ∂μ ≤ 4 * ε := by
  obtain ⟨N, h⟩ := h ε e0
  obtain ⟨M, m⟩ := exists_nat_one_div_lt e0
  refine ⟨N + M, fun s l => ?_⟩
  have key a b : ∫ ω, |s.ker p ω 0 1| ∂μ ≤ 2 * ε + (∫ ω, s.ker p ω (s a) (s b) ^ 2 ∂μ) / ε + if s b = s a then 1 else 0 := by
    split_ifs with e
    · exact (le_of_abs_le (abs_integral_le fun ω => by simpa using s.abs_ker ω 0 1 fun x _ => one x)).trans (le_add_of_nonneg_left (by positivity))
    obtain ⟨f, inj, e⟩ : ∃ f : ℕ → ℕ, Injective f ∧ f (s a) = 0 ∧ f (s b) = 1 :=
      ⟨fun n => if n = s a then 0 else if n = s b then 1 else n + 2, fun m n => by clear * -; grind, by simp [e]⟩
    have same := x.integral_res inj fun ω => |s.ker p ω (s a) (s b)|
    simp only [s.ker_res _ _ _ _ inj, e] at same
    have n : N < s.n := by omega
    have := integral_le_add (μ := μ) (k := (|s.ker p · 0 1|)) (fun ω => |s.ker p ω 0 1 - (s.map inj).ker p ω 0 1|) (|(s.map inj).ker p · 0 1|)
      fun _ => sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub ..)
    linarith [h s (s.map inj) n n 0 1, integral_abs_le (μ := μ) e0 (s.ker p · (s a) (s b))]
  have sq : 𝔼 a, 𝔼 b, ∫ ω, s.ker p ω (s a) (s b) ^ 2 ∂μ ≤ ε * ε := by
    have := integral_mono (μ := μ) integrable integrable fun ω => s.expect_ker_sq ω low
    rw [integral_expect] at this
    convert this using 2
    · rw [integral_expect]
    · simp [sq]
  have := le_expect univ_nonempty fun a _ => le_expect univ_nonempty fun b _ => key a b
  simp only [expect_add_distrib, Fintype.expect_const, ← expect_div] at this
  linarith [(div_le_iff₀ e0).2 sq, expect_le univ_nonempty fun a _ => s.expect_eq_le (N := M) (by omega) (s a)]

structure IsKernel (μ : Measure Arr) (P : Arr → ℕ → ℕ → ℝ) : Prop where
  measurable : Measurable P
  eq {f : ℕ → ℕ} : Injective f → ∀ᵐ ω ∂μ, P (res f ω) = res f (P ω)
  rank : ∀ᵐ ω ∂μ, ∃ r, P ω ∈ gramMatrices r

theorem Exchangeable.exists_kernel (x : Exchangeable μ) (e0 : 0 < ε) :
    ∃ P, IsKernel μ P ∧ ∃ N, ∀ s : Sample, N < s.n → ∫⁻ ω, ‖s.common ω 0 1 - P ω 0 1‖ₑ ∂μ ≤ .ofReal ε := by
  obtain ⟨η, n0, rfl⟩ : ∃ η > 0, ε = 9 * η := ⟨ε / 9, by positivity, by ring⟩
  obtain ⟨p, z, one, I⟩ := exists_continuous_zero_one_of_isClosed (s := {x : ℝ | |x| ≤ η}) (t := {x | 2 * η ≤ |x|})
    (isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop)) (Set.disjoint_left.2 fun x => by simp; intro; linarith)
  obtain ⟨P, t, m, big, lim⟩ := (x.stable p.continuous).exists_limit
  have lim₁ : ∀ᵐ ω ∂μ, Tendsto (fun j => (t j).ker p ω) atTop (𝓝 (P ω)) := lim injective_id
  refine ⟨P, ⟨m, fun {f} i => ?_, lim₁.mono fun ω l => ?_⟩, ?_⟩
  · filter_upwards [lim i, (x i).quasiMeasurePreserving.ae lim₁] with ω a b
    exact tendsto_nhds_unique b (((continuous_res f).tendsto _).comp a)
  · obtain ⟨r, -, h⟩ := Set.mem_iUnion₂.1 <| ((Set.finite_Iic ⌊1 / η ^ 2⌋₊).isClosed_biUnion fun r _ => isClosed_gramMatrices r).mem_of_tendsto l <|
      .of_forall fun j => by simpa using (t j).ker_mem ω n0 (I · |>.1) (I · |>.2) fun x h => le_of_not_ge fun l => h (z l)
    exact ⟨r, h⟩
  have b x : |1 - p x| ≤ 1 := abs_le.2 ⟨by linarith [(I x).2], by linarith [(I x).1]⟩
  obtain ⟨M, small⟩ := (x.stable (p := (1 - p ·)) (by fun_prop)).small x (ε := 2 * η) (by positivity) b fun x => by
    obtain l | l := le_total (2 * η) |x|
    · simp [one l, n0.le]
    · rw [mul_comm]; exact (abs_mul_le_left (b x)).trans l
  refine (x.stable_one η n0).imp fun N h s l => ?_
  calc _ = ∫⁻ ω, liminf (fun j => ‖s.common ω 0 1 - (t j).ker p ω 0 1‖ₑ) atTop ∂μ :=
        lintegral_congr_ae (lim₁.mono fun ω l => (((l.apply_nhds 0).apply_nhds 1).const_sub _).enorm.liminf_eq.symm)
    _ ≤ _ := (lintegral_liminf_le fun j => by fun_prop).trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [eventually_gt_atTop N, eventually_gt_atTop M] with j a b
  rw [← ofReal_integral_norm_eq_lintegral_enorm integrable]; gcongr
  refine (integral_le_add _ _ (fun ω => ?_) ?_ ?_ ?_).trans ((add_le_add (h s _ l (a.trans (big j)) 0 1) (small _ (b.trans (big j)))).trans (by linarith))
  · simpa only [Sample.ker_sub, Sample.ker_one, Real.norm_eq_abs] using abs_sub_le ..
  all_goals fun_prop

end FiniteCoverTheory.ApproximateModules.Arrays
