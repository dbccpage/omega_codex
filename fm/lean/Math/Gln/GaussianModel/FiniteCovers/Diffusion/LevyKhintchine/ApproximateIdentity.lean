import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Mollifiers

noncomputable section
namespace FiniteCoverTheory.Diffusion.Levy
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set Filter Topology Metric Function
open GaussianFoundations.Zeros.Formula (half half_pos' halfMass_eq continuous_half)
variable {Z : Flow} {A β f g : Z → ℝ} {b c : ℝ}

def Within (b : ℝ) (A : Z → ℝ) : Prop := ∀ z, A z ≠ 0 → |Z.pos z| ≤ b

theorem isCompact_within (Z : Flow) (b : ℝ) : IsCompact {z | |Z.pos z| ≤ b} := by simpa only [abs_le] using Z.isCompact_setOf_pos_mem_Icc (-b) b

theorem Within.zero (h : Within b A) {z} (n : ¬|Z.pos z| ≤ b) : A z = 0 := by_contra fun e => n (h z e)

theorem Within.compact (h : Within b A) : HasCompactSupport A := .intro (isCompact_within Z b) fun _ => h.zero

theorem exists_within (k : HasCompactSupport A) : ∃ b, Within b A :=
  (k.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun _ h z n => h z (subset_tsupport _ n)

theorem Within.conv (h : Within c β) (k : Within b A) : Within (c + b) (conv β A) := fun z n => by
  obtain ⟨x, p, y, q, rfl⟩ := support_conv β A n
  grw [Z.pos_mul, abs_add_le, h x p, k y q]

structure IsPeak (β : Z → ℝ) : Prop where
  bdd : IsBdd β
  nonneg : 0 ≤ β
  within : Within 1 β
  one : halfMass β = 1

namespace IsPeak
variable (h : IsPeak β)
include h

theorem integrable (c : Continuous f) : Integrable fun z => β z * f z := h.bdd.integrable_smul c

theorem integral_half (c : ℝ) : ∫ z, β z * (c * half z) = c := by
  simp only [mul_comm (β _), mul_assoc, integral_const_mul, ← halfMass_eq h.nonneg, h.one, mul_one]

theorem integral_le (c : Continuous f) (d : Continuous g) (l : ∀ z, β z ≠ 0 → f z ≤ g z) : ∫ z, β z * f z ≤ ∫ z, β z * g z :=
  integral_mono (h.integrable c) (h.integrable d) fun z => by
    by_cases e : β z = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (l z e) (h.nonneg z)

end IsPeak

def peak (Z : Flow) : Filter (Z → ℝ) := comap (fun β => ∫ z, β z * dist z 1) (𝓝 0) ⊓ 𝓟 {β | IsPeak β}

theorem hasBasis_peak : (peak Z).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {β | ∫ z, β z * dist z 1 ≤ ε ∧ IsPeak β} :=
  ((nhds_basis_closedBall.comap _).inf_principal _).congr (fun _ => .rfl) fun ε _ => Set.ext fun β => and_congr_left fun h : IsPeak β => by
    have : 0 ≤ ∫ z, β z * dist z 1 := integral_nonneg fun z => mul_nonneg (h.nonneg z) dist_nonneg
    simp [abs_of_nonneg this]

theorem eventually_peak : ∀ᶠ β in peak Z, IsPeak β := mem_inf_of_right (mem_principal_self _)

theorem tendsto_peak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Z → E} (c : Continuous f) :
    Tendsto (fun β : Z → ℝ => ∫ z, β z • f z) (peak Z) (𝓝 (f 1)) := by
  refine (hasBasis_peak.tendsto_iff nhds_basis_closedBall).2 fun ε p => ?_
  have d : Continuous fun z => f z - half z • f 1 := by fun_prop
  obtain ⟨δ, q, near⟩ := Metric.eventually_nhds_iff.1
    (d.norm.continuousAt.eventually_lt (g := fun z => ε / 2 * half z) (x₀ := 1) (by fun_prop) (by simpa))
  obtain ⟨M, r, far⟩ := ((isCompact_within Z 1).image d).isBounded.exists_pos_norm_le
  refine ⟨ε / 2 / (M / δ), by positivity, fun β ⟨l, h⟩ => mem_closedBall_iff_norm.2 ?_⟩
  have e : (∫ z, β z • f z) - f 1 = ∫ z, β z • (f z - half z • f 1) := by
    simp only [smul_sub]
    rw [integral_sub (h.bdd.integrable_smul c) (h.bdd.integrable_smul (by fun_prop))]
    have := h.integral_half 1
    simp_all [smul_smul, integral_smul_const]
  grw [e, norm_integral_le_integral_norm]
  simp only [norm_smul, Real.norm_of_nonneg (h.nonneg _)]
  refine (h.integral_le (g := fun z => ε / 2 * half z + M / δ * dist z 1) d.norm (by fun_prop) fun z n => ?_).trans ?_
  · have := half_pos' z
    obtain k | k := lt_or_ge (dist z 1) δ
    · exact le_add_of_le_of_nonneg (near k).le (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (by grw [← k, far _ ⟨z, h.within z n, rfl⟩, div_mul_cancel₀ _ q.ne'])
  simp only [mul_add]
  rw [integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop)), h.integral_half]
  simp only [mul_left_comm (β _), integral_const_mul]
  grw [l, mul_div_cancel₀ _ (by positivity), add_halves]

theorem tendsto_mass : Tendsto mass (peak Z) (𝓝 1) := by simpa using! tendsto_peak (Z := Z) (continuous_const (y := (1 : ℝ)))

theorem tendsto_comass : Tendsto comass (peak Z) (𝓝 1) := by simpa [mul_comm _ (Z.exp _)] using! tendsto_peak Z.continuous_exp

open scoped Matrix.Norms.Frobenius in
theorem tendsto_hat (σ : URep Z) (s : ℂ) (a : IsBdd A) : Tendsto (fun β => σ.hat s (conv β A)) (peak Z) (𝓝 (σ.hat s A)) := by
  have c := σ.continuous
  have := (tendsto_peak (f := fun z => Complex.exp (s * Z.pos z) • σ.hom z) (by fun_prop)).mul_const (σ.hat s A)
  simpa using! this.congr' (eventually_peak.mono fun β h => by simp only [σ.hat_conv _ h.bdd a, σ.hat_eq_integral _ h.bdd] :
    _ =ᶠ[_] fun β => σ.hat s (conv β A))

theorem halfMass_smul (p : 0 ≤ c) : halfMass (c • A) = c * halfMass A := by
  simp [halfMass, abs_of_nonneg p, mul_left_comm _ c, integral_const_mul]

def shrink (𝓔 : Energy Z) : Filter (Z → ℝ) := comap support (𝓝 1).smallSets ⊓ 𝓟 {β | 𝓔.Tame β ∧ halfMass β = 1}

variable (𝓔 : Energy Z)

instance : (shrink 𝓔).NeBot := .mono (f := Formula.mollifierFilter 𝓔) inferInstance (inf_le_inf_left _ (principal_mono.2 fun _ h => ⟨h.tame, h.one⟩))

instance : (shrink 𝓔).IsCountablyGenerated :=
  have := (nhds_basis_ball_inv_nat_succ (x := (1 : Z))).smallSets.isCountablyGenerated
  Inf.isCountablyGenerated ..

theorem hasBasis_shrink : (shrink 𝓔).HasBasis (fun δ : ℝ => 0 < δ) fun δ => {β | support β ⊆ ball 1 δ ∧ 𝓔.Tame β ∧ halfMass β = 1} :=
  (nhds_basis_ball.smallSets.comap _).inf_principal _

theorem shrink_le : shrink 𝓔 ≤ peak Z := ((hasBasis_shrink 𝓔).le_basis_iff hasBasis_peak).2 fun ε p => by
  obtain ⟨δ, q, near⟩ := Metric.eventually_nhds_iff.1
    (ContinuousAt.eventually_lt (f := fun z : Z => dist z 1) (g := fun z => ε * half z) (x₀ := 1) (by fun_prop) (by fun_prop) (by simpa))
  refine ⟨min δ 1, by positivity, fun β ⟨s, t, o⟩ => ?_⟩
  have h : IsPeak β := ⟨Formula.bdd t, t.nonneg, fun z n => by simpa using (Z.abs_pos_sub_le z 1).trans (lt_min_iff.1 (s n)).2.le, o⟩
  exact ⟨(h.integral_le (by fun_prop) (by fun_prop) fun z n => (near (lt_min_iff.1 (s n)).1).le).trans (h.integral_half ε).le, h⟩

include 𝓔 in
theorem frequently_test : ∃ᶠ β in peak Z, β ∈ flowTestFunctions Z := hasBasis_peak.frequently_iff.2 fun ε p => by
  obtain ⟨β, ⟨s, t, -⟩, l, h⟩ := Filter.nonempty_of_mem
    (inter_mem ((hasBasis_shrink 𝓔).mem_of_mem one_half_pos) (shrink_le 𝓔 (hasBasis_peak.mem_of_mem (half_pos p))))
  have k := isCompact_within Z 1
  have d : Continuous fun z : Z => dist z 1 := by fun_prop
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos p) (∫ z, {z | |Z.pos z| ≤ 1}.indicator (dist · 1) z)
  obtain ⟨B, m, sub, near⟩ := flowTestFunctions.dense t.2 t.compact (U := Ioo (-1) 1) isOpen_Ioo (fun z m => abs_lt.1 <| by
    simpa using ((Z.abs_pos_sub_le z 1).trans (closure_ball_subset_closedBall (closure_mono s m))).trans_lt one_half_lt_one) q
  have n : 0 ≤ B := fun z => (h.nonneg z).trans (near z).1
  have w : Within 1 B := fun z e => (abs_lt.2 (sub (subset_tsupport _ e))).le
  have b := flowTestFunctions.isBdd m
  have o : 1 ≤ halfMass B := by
    rw [← h.one, halfMass_eq n, halfMass_eq h.nonneg]
    exact mass_mono (h.bdd.continuous_mul continuous_half) (b.continuous_mul continuous_half)
      fun z => mul_le_mul_of_nonneg_left (near z).1 (half_pos' z).le
  have r : IsPeak ((halfMass B)⁻¹ • B) := ⟨b.smul _, smul_nonneg (by positivity) n, fun z e => w z (right_ne_zero_of_mul e), by
    rw [halfMass_smul (by positivity), inv_mul_cancel₀ (by positivity)]⟩
  have i := ((d.continuousOn.integrableOn_compact (μ := volume) k).integrable_indicator k.measurableSet).mul_const η
  refine ⟨_, ⟨(integral_mono (r.integrable d) ((h.integrable d).add i) fun z => ?_).trans ?_, r⟩, Submodule.smul_mem _ _ m⟩
  · by_cases e : |Z.pos z| ≤ 1
    · have := (mul_le_of_le_one_left (n z) (inv_le_one_of_one_le₀ o)).trans (near z).2
      simp [e]; nlinarith [dist_nonneg (x := z) (y := 1)]
    · simp [e, w.zero e, h.within.zero e]
  · rw [integral_add' (h.integrable d) i, integral_mul_const]; linarith

end FiniteCoverTheory.Diffusion.Levy
