import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.HolomorphicDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
set_option linter.unusedSectionVars false
local notation:10000 n "!" => Nat.factorial n
namespace ArtinAllFields.EF.An.Runge
open ArtinSoluble ArtinSoluble.L Filter Topology IsUltrametricDist
open ArtinSoluble.P (padicLogarithm)
variable (p : ℕ) [hp : Fact p.Prime] {G C V : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAddCommGroup V] [NormedSpace C V]

def fn : Chars G C →* G → C := ⟨⟨fun χ g => χ g, rfl⟩, fun _ _ => rfl⟩
@[simp] theorem fn_apply (χ : Chars G C) (g) : fn χ g = χ g := rfl

theorem exists_seq {U : Set (Chars G C)} {f : Chars G C → V} (h : Chars.Approx U f) (a : Chars.Affinoid U) :
    ∃ (F : ℕ → (G → C) →L[C] V) (M : ℝ), TendstoUniformlyOn (fun j χ => F j (fn χ)) f atTop U ∧ ∀ j, ∀ χ ∈ U, ‖F j (fn χ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.unif.bdd a.unif
  have (j : ℕ) : ∃ F : (G → C) →L[C] V, ∀ χ ∈ U, ‖f χ - F (fn χ)‖ ≤ 1 / (j + 1) := by
    obtain ⟨a, h⟩ := h (1 / (j + 1)) (by positivity)
    exact ⟨∑ g ∈ a.support, (ContinuousLinearMap.proj (R := C) (φ := fun _ : G => C) g).smulRight (a g), by simpa [Chars.poly, Finsupp.sum] using h⟩
  choose F hF using this
  refine ⟨F, M + 1, Metric.tendstoUniformlyOn_iff.2 fun ε e => ?_, fun j χ m =>
    (norm_le_insert (f χ) _).trans (add_le_add (hM χ m) ((hF j χ m).trans (div_le_self zero_le_one (by simp))))⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const e] with j lt χ m
  rw [dist_eq_norm]; exact (hF j χ m).trans_lt lt

structure Avg (k : ℕ) (s : Finset ℕ) where
  I : Finset ℕ
  x : ℕ → PadicAlgCl p
  c : ℕ → PadicAlgCl p
  hx : ∀ i, ‖x i‖ = 1
  hc : ∀ i, ‖c i‖ = 1
  eq : ∀ n ∈ s, ∑ i ∈ I, c i * x i ^ n = if n = k then 1 else 0

def avg (k : ℕ) (s : Finset ℕ) : Avg p k s := Classical.choice <| by
  obtain ⟨q, le, pr⟩ := Nat.exists_infinite_primes (p + k + s.sup id + 1)
  have : NeZero q := ⟨pr.ne_zero⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) q
  have z : ‖ζ‖ = 1 := (h.isOfFinOrder pr.ne_zero).norm_eq_one
  have nq : ‖(q : PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff, Nat.coprime_primes hp.out pr]; omega
  refine ⟨⟨.range q, (ζ ^ ·), fun i => (q : PadicAlgCl p)⁻¹ * (ζ ^ k)⁻¹ ^ i, by simp [z], by simp [z, nq], fun n m => ?_⟩⟩
  have : n ≤ s.sup id := Finset.le_sup (f := id) m
  have z0 := pow_ne_zero k (h.ne_zero pr.ne_zero)
  rw [Finset.sum_congr rfl fun i _ => show _ = (q : PadicAlgCl p)⁻¹ * (ζ ^ n / ζ ^ k) ^ i by ring, ← Finset.mul_sum]
  split_ifs with e
  · simp [e, div_self z0]
  · rw [geom_sum_eq (div_ne_one_of_ne fun k => e (h.pow_inj (by omega) (by omega) k)), div_pow, pow_right_comm, pow_right_comm ζ k]
    simp [h.pow_eq_one]

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist V]
local notation "ι" => algebraMap (PadicAlgCl p) C

theorem tendsto_avg {a : ℕ → V} {f : PadicAlgCl p → V} (h : ∀ x, ‖x‖ = 1 → HasSum (fun n => ι x ^ n • a n) (f x)) (k) :
    Tendsto (fun s => ∑ i ∈ (avg p k s).I, ι ((avg p k s).c i) • f ((avg p k s).x i)) atTop (𝓝 (a k)) := by
  have z : Tendsto (‖a ·‖) cofinite (𝓝 0) := by simpa using (h 1 norm_one).summable.tendsto_cofinite_zero.norm
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [eventually_ge_atTop (insert k (eventually_cofinite.1 (z.eventually_le_const e)).toFinset)] with s le
  generalize avg p k s = A
  rw [mem_closedBall_iff_norm, ← ((hasSum_sum (s := A.I) fun i _ => (h _ (A.hx i)).const_smul (ι (A.c i))).sub (hasSum_ite_eq k (a k))).tsum_eq]
  refine norm_tsum_le_of_forall_le fun n => ?_
  simp only [smul_smul, ← Finset.sum_smul, ← map_pow, ← map_mul, ← map_sum]
  by_cases m : n ∈ s
  · rw [A.eq n m]; split_ifs with c <;> simp [c, e.le]
  have : n ≠ k ∧ ‖a n‖ ≤ ε := by simpa using mt (@le n) m
  rw [if_neg this.1, sub_zero, norm_smul, norm_algebraMap']
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_sum_le_of_forall_le_of_nonneg zero_le_one (by simp [A.hx, A.hc]))).trans this.2

theorem cauchy {a : ℕ → V} {f : PadicAlgCl p → V} (h : ∀ x, ‖x‖ = 1 → HasSum (fun n => ι x ^ n • a n) (f x)) {M : ℝ} (le : ∀ x, ‖x‖ = 1 → ‖f x‖ ≤ M) (k) :
    ‖a k‖ ≤ M :=
  le_of_tendsto' (tendsto_avg p h k).norm fun s => norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (le 1 norm_one)) fun i _ => by
    rw [norm_smul, norm_algebraMap', Avg.hc, one_mul]; exact le _ (Avg.hx _ _)

variable [NormedAlgebra ℚ_[p] C]

variable (C) in
theorem p_ne : (p : C) ≠ 0 := norm_pos_iff.1 (by rw [Pow.norm_p]; exact Pow.inv_p_pos p)

variable (C) in
theorem tendsto_p : Tendsto ((p : C) ^ · : ℕ → C) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [Pow.norm_p]; exact Pow.inv_p_lt p)

theorem exists_disc {Q : C → Prop} (h : ∀ᶠ x in 𝓝 0, Q x) : ∃ k : ℕ, ∀ x : C, ‖x‖ ≤ 1 → Q (x * p ^ k) := by
  obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  obtain ⟨k, hk⟩ := ((tendsto_p p C).eventually_mem (Metric.ball_mem_nhds 0 e)).exists
  exact ⟨k, fun x le => h _ ((balanced_ball_zero (𝕜 := C)).smul_mem le hk)⟩

variable {p} [IsUltrametricDist C] [IndComplete p C] [IsFiniteZpModule p G] {d : G → C}
include p

theorem ev_small (hc : Continuous d) {ε : ℝ} (e : 0 < ε) : ∀ᶠ x : C in 𝓝 0, ∀ g, ‖x * d g‖ < ε := by
  simpa only [Set.mem_univ, true_imp_iff] using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : C)) (P := fun x g => ‖x * d g‖ < ε)
    fun g _ => ((continuous_fst.mul hc.snd').norm.tendsto (0, g)).eventually_lt_const (by simpa using e)

theorem exp_spec (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) {x : C} (h : ∀ g, ‖x * d g‖ < (p : ℝ)⁻¹) (g) :
    ‖(expChar (x • d) g : C) - 1‖ = ‖x * d g‖ ∧ padicLogarithm (expChar (x • d) g : C) = x * d g ∧ (expChar (x • d) g : C) = NormedSpace.exp (x * d g) := by
  have := Algebra.charZero_of_charZero ℚ_[p] C
  obtain ⟨χ, k⟩ := Chars.exists_char_padicLog_eq_of_norm_lt p (hc.const_mul x) (by simp [hd, mul_add]) h
  have e (g) : (χ g : C) = NormedSpace.exp (x * d g) := by
    rw [NormedSpace.exp_eq_tsum_div, ← (k g).2]; exact (HasLog.hasSum_exp_padicLog ((k g).1.trans_lt (h g))).tsum_eq.symm
  have : (expChar (x • d) g : C) = χ g :=
    (Classical.epsilon_spec (p := fun χ : Chars G C => ∀ g, (χ g : C) = NormedSpace.exp (x * d g)) ⟨χ, e⟩ g).trans (e g).symm
  rw [this]; exact ⟨(k g).1, (k g).2, e g⟩

theorem ev_exp (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ x : C in 𝓝 0, expChar (x • d) ∈ Chars.ball C .univ ε ∧ ∀ g, ‖(expChar (x • d) g : C) - 1‖ < (p : ℝ)⁻¹ ∧ padicLogarithm (expChar (x • d) g : C) = x * d g := by
  filter_upwards [ev_small hc e, ev_small hc (Pow.inv_p_pos p)] with x a b
  have k := exp_spec hc hd b
  exact ⟨fun g _ => (k g).1.trans_le (a g).le, fun g => ⟨(k g).1.trans_lt (b g), (k g).2.1⟩⟩

theorem hasSum_exp {φ : G → C} {x t : C} (h : ∀ g, ‖φ g - 1‖ < (p : ℝ)⁻¹ ∧ padicLogarithm (φ g) = x * t * d g) :
    HasSum (fun n => x ^ n • (n ! : C)⁻¹ • (t • d) ^ n) φ :=
  Pi.hasSum.2 fun g => (HasLog.hasSum_exp_padicLog (h g).1).congr_fun fun n => by simp only [(h g).2, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]; ring

theorem series [CompleteSpace V] {X : Set (Chars G C)} {f : Chars G C → V} (h : HolOn X f) (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b)
    (k : ∀ᶠ x : C in 𝓝 0, expChar (x • d) ∈ X) : ∃ a : ℕ → V, ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a n) (f (expChar (x • d))) := by
  have af := (Chars.affinoid_ball (G := G) (C := C) one_half_lt_one).mono (Set.inter_subset_right (s := X))
  obtain ⟨F, M, u, bd⟩ := exists_seq (h _ Set.inter_subset_left af) af
  obtain ⟨j, H⟩ := exists_disc p (k.and (ev_exp hc hd one_half_pos))
  have t0 := pow_ne_zero j (p_ne p C)
  generalize (p : C) ^ j = t at H t0
  have m (x le) := Set.mem_inter (H x le).1 (H x le).2.1
  obtain ⟨φ, s⟩ : ∃ φ : ℕ → G → C, ∀ x : C, ‖x‖ ≤ 1 → HasSum (fun n => x ^ n • φ n) (fn (expChar ((x * t) • d))) := ⟨_, fun x le => hasSum_exp (H x le).2.2⟩
  have c (L : (G → C) →L[C] V) {M : ℝ} (le : ∀ χ ∈ X ∩ Chars.ball C .univ (1 / 2), ‖L (fn χ)‖ ≤ M) : ∀ n, ‖L (φ n)‖ ≤ M :=
    cauchy p (fun x e => by simpa only [map_smul] using L.hasSum (s (ι x) (by simp [e]))) (C := C) fun x e => le _ (m (ι x) (by simp [e]))
  have ex (n : ℕ) : ∃ a, Tendsto (fun j => F j (φ n)) atTop (𝓝 a) := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε e => by
    refine (Metric.uniformCauchySeqOn_iff.1 u.uniformCauchySeqOn _ (half_pos e)).imp fun N h i a j b => ?_
    simp only [dist_eq_norm] at h ⊢
    exact (c (F i - F j) (fun χ m => (h i a j b χ m).le) n).trans_lt (half_lt_self e)
  choose a ha using ex
  refine ⟨fun n => (t ^ n)⁻¹ • a n, ?_⟩
  filter_upwards [((continuous_id.div_const t).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with x (lt : ‖x / t‖ < 1)
  have sm := (summable_geometric_of_lt_one (norm_nonneg _) lt).mul_right M
  have le (j n) : ‖(x / t) ^ n • F j (φ n)‖ ≤ ‖x / t‖ ^ n * M := by rw [norm_smul, norm_pow]; gcongr; exact c _ (bd j) n
  have li (n) := (ha n).const_smul ((x / t) ^ n)
  have := tendsto_tsum_of_dominated_convergence sm li (.of_forall le)
  simp only [← map_smul, fun j => ((F j).hasSum (s _ lt.le)).tsum_eq] at this
  have := (sm.of_norm_bounded fun n => le_of_tendsto' (li n).norm (le · n)).hasSum_iff.2 (tendsto_nhds_unique this (u.tendsto_at (m _ lt.le)))
  rw [div_mul_cancel₀ _ t0] at this
  simpa only [smul_smul, ← div_eq_mul_inv, div_pow] using this

end ArtinAllFields.EF.An.Runge
