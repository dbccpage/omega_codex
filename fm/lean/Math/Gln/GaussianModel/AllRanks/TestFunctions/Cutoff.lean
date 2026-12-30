import Gln.GaussianModel.AllRanks.TestFunctions.ExponentExpansion
import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸 ComplexConjugate
open scoped SchwartzMap ContDiff

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} {u : Euc ι} {x : ι → 𝔸}

def cutoffBump : ContDiffBump (0 : Euc ι) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩

def schwartzBump : 𝓢(Euc ι, ℝ) := cutoffBump.hasCompactSupport.toSchwartzMap cutoffBump.contDiff

theorem bump_eq_one_of_norm_le_half (h : ‖u‖ ≤ 2⁻¹) : schwartzBump u = 1 := cutoffBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)
theorem schwartzBump_nonneg : 0 ≤ schwartzBump u := cutoffBump.nonneg
theorem abs_bump_le_one : |schwartzBump u| ≤ 1 := (abs_of_nonneg schwartzBump_nonneg).trans_le cutoffBump.le_one
theorem norm_lt_one_of_bump_ne_zero (h : schwartzBump u ≠ 0) : ‖u‖ < 1 := mem_ball_zero_iff.1 (cutoffBump.support_eq.le h)

theorem isTest_cutoff (c : ℝ) (φ : Test ι E) : IsTest fun x => schwartzBump (c • real x) • φ x := by
  refine HasLevel.isTest ⟨φ.level_ne_zero, fun n => φ.hasLevel.support (right_ne_zero_of_smul n), fun p q => by rw [p, φ.hasLevel.periodic p q]⟩
    fun k => ⟨2 ^ k * (max 1 |c| ^ k * Schwartz.size k (schwartzBump (ι := ι))) * φ.seminorm k, fun y => ?_⟩
  simpa only [Schwartz.Decays, real_vec, mul_div] using ((Schwartz.decays schwartzBump k).bound.scale (le_max_left 1 |c|) (le_max_right ..)).smul (φ.decays k y)

def cutoff (R : ℝ) : Test ι E →ₗ[ℝ] Test ι E := ⟨⟨fun φ => ⟨_, isTest_cutoff R⁻¹ φ⟩, fun _ _ => ext fun _ => smul_add ..⟩, fun c φ => ext fun x => smul_comm _ c (φ x)⟩

theorem cutoff_apply (R) (φ : Test ι E) (x) : cutoff R φ x = schwartzBump (R⁻¹ • real x) • φ x := rfl

theorem level_cutoff_dvd (R) (φ : Test ι E) : (cutoff R φ).level ∣ φ.level := HasLevel.dvd
  ⟨φ.level_ne_zero, fun n => φ.hasLevel.support fun z => n (by simp [cutoff_apply, z]), fun p q => by rw [cutoff_apply, cutoff_apply, p, φ.hasLevel.periodic p q]⟩

theorem norm_cutoff_le (R) (φ : Test ι E) (x) : ‖cutoff R φ x‖ ≤ ‖φ x‖ := by rw [cutoff_apply, norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) abs_bump_le_one

theorem of_cutoff {φ : Test ι E} (p : 0 < R) (h : cutoff R φ x ≠ 0) : ‖real x‖ ≤ R := by
  rw [cutoff_apply] at h
  simpa [norm_smul, abs_of_pos p, inv_mul_le_one₀ p] using (norm_lt_one_of_bump_ne_zero (left_ne_zero_of_smul h)).le

theorem cutoff_eq (φ : Test ι E) (p : 0 < R) (h : 2 * ‖real x‖ ≤ R) : cutoff R φ x = φ x := by
  rw [cutoff_apply, bump_eq_one_of_norm_le_half (by rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ p]; linarith), one_smul]

variable (ι E) in
theorem seminorm_sub_cutoff (k m : ℕ) : ∃ C > 0, ∀ (φ : Test ι E) (R : ℝ), 1 ≤ R → R ^ m * (φ - cutoff R φ).seminorm k ≤ C * φ.seminorm (k + m) := by
  have := Schwartz.size_nonneg k (schwartzBump (ι := ι))
  refine ⟨2 ^ k * (1 + Schwartz.size k (schwartzBump (ι := ι))) * 2 ^ m, by positivity, fun φ R o => (le_div_iff₀' (by positivity)).1 (Decays.le fun y => ?_)⟩
  have d := (Schwartz.decays (-schwartzBump (ι := ι)) k).bound.scale (c := R⁻¹) le_rfl ((abs_of_pos (by positivity)).trans_le (inv_le_one_of_one_le₀ o))
  rw [show (fun u => (φ - cutoff R φ) (vec u y)) = fun u => (1 + (-schwartzBump (ι := ι)) (R⁻¹ • u)) • φ (vec u y) by ext; simp [cutoff_apply]; module]
  have := φ.seminorm_nonneg (k + m)
  refine (((Schwartz.Bound.const k (1 : ℝ)).add d).smul (Schwartz.Bound.of_le (φ.decays (k + m) y) (k.le_add_right m))).decays_on (by positivity) fun u s => ?_
  have r : 2⁻¹ ≤ ‖R⁻¹ • u‖ := by
    refine closure_minimal (t := {u : Euc ι | 2⁻¹ ≤ ‖R⁻¹ • u‖}) ?_ (isClosed_le continuous_const (by fun_prop)) s
    exact Function.support_subset_iff'.2 fun u h => by simp [bump_eq_one_of_norm_le_half (le_of_not_ge h)]
  rw [norm_smul_of_nonneg (by positivity), le_inv_mul_iff₀ (by positivity)] at r
  rw [norm_one, Schwartz.size_neg, one_pow, le_div_iff₀ (by positivity)]
  grw [show R ≤ 2 * (1 + ‖u‖) by linarith]
  exact le_of_eq (by rw [mul_pow, pow_add]; field_simp)

theorem tendsto_cutoff (φ : Test ι E) (m k : ℕ) : Tendsto (fun R : ℝ => R ^ m * (φ - cutoff R φ).seminorm k) atTop (𝓝 0) := by
  obtain ⟨C, -, h⟩ := seminorm_sub_cutoff ι E k (m + 1)
  refine squeeze_zero' ?_ ?_ (tendsto_id.const_div_atTop (C * φ.seminorm (k + (m + 1)))) <;> filter_upwards [eventually_ge_atTop 1] with R o
  · exact mul_nonneg (by positivity) (seminorm_nonneg ..)
  · rw [id, le_div_iff₀ (by positivity)]; linear_combination h φ R o

theorem exists_plateau {K U : Set (ι → 𝔸)} (c : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ φ : Test ι ℝ, (∀ x ∈ K, φ x = 1) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U := by
  obtain ⟨L, l, i, u⟩ := exists_compact_between c o s
  obtain ⟨β, -, one, z⟩ : ∃ β : Test ι ℝ, (∀ x, 0 ≤ β x) ∧ (∀ x ∈ K, 1 ≤ β x) ∧ ∀ x ∉ L, β x = 0 := by
    refine c.induction_on ⟨0, by simp⟩ (fun s t l ⟨β, a, b, c⟩ => ⟨β, a, fun x m => b x (l m), c⟩)
      (fun s t ⟨β, a, b, c⟩ ⟨γ, p, q, r⟩ => ⟨β + γ, fun x => add_nonneg (a x) (p x), fun x m => m.elim
        (fun m => le_add_of_le_of_nonneg (b x m) (p x)) fun m => le_add_of_nonneg_of_le (a x) (q x m), by simp +contextual [c, r]⟩) fun a m => ?_
    obtain ⟨V, v, W, w, h⟩ := mem_nhds_prod_iff.1 <|
      Continuous.tendsto' (f := fun p : Euc ι × (ι → 𝔸f) => vec p.1 p.2 + a) (by fun_prop) (0, 0) a (by simp) (mem_interior_iff_mem_nhds.1 (i m))
    obtain ⟨r, p, v⟩ := Metric.mem_nhds_iff.1 v
    obtain ⟨N, n, w⟩ := (divisible_ne_zero.and (eventually_lattice_subset w)).exists
    obtain ⟨β, -, e, -, b, z⟩ := exists_bump ι p n
    refine ⟨{x | 1 ≤ ((2 : ℝ) • translate a β) x}, nhdsWithin_le_nhds ((((2 : ℝ) • translate a β).continuous.tendsto a).eventually_const_le (by simp [e])),
      (2 : ℝ) • translate a β, by simp [b], fun _ => id, fun x => ?_⟩
    contrapose!; intro k
    obtain ⟨c, d⟩ := z (x - a) (by simpa using k)
    simpa only [Set.mem_preimage, vec_real_finite, sub_add_cancel] using h (Set.mk_mem_prod (v (mem_ball_zero_iff.2 c)) (w _ d))
  have t : tsupport (fun x => Real.smoothTransition (β x)) ⊆ L := closure_minimal (Function.support_subset_iff'.2 (by simp +contextual [z])) l.isClosed
  refine ⟨⟨fun x => Real.smoothTransition (β x), ⟨_, β.hasLevel.map _ Real.smoothTransition.zero⟩, fun y => ?_⟩,
    fun x m => Real.smoothTransition.one_of_one_le (one x m), fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    l.of_isClosed_subset isClosed_closure t, t.trans u⟩
  have : HasCompactSupport (Real.smoothTransition ∘ β.slice y) := .intro (l.image continuous_real) fun u n => by simp [z (vec u y) fun m => n ⟨_, m, rfl⟩]
  exact ⟨this.toSchwartzMap (Real.smoothTransition.contDiff.comp ((β.slice y).smooth ⊤)), fun _ => rfl⟩

theorem parseval (φ ψ : Test ι ℂ) : ∫ ξ, transform φ ξ * conj (transform ψ ξ) = ∫ x, φ x * conj (ψ x) := by
  have (x : ι → 𝔸) : transform (map Complex.conjCLE.toContinuousLinearMap (transform ψ)) x = conj (ψ x) := by
    rw [← ψ.inversion x, transform_apply, ← integral_conj]; simp [conj_psi]
  simpa [this] using integral_transform_smul φ (map Complex.conjCLE.toContinuousLinearMap (transform ψ))

end Grand.Test
