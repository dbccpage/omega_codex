import Gln.ForMathlib.Complex.Holomorphic.Osgood

open Topology Filter Asymptotics Metric Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

def VanishesToOrder (g : E → F) (p : E) (t : ℕ) : Prop := g =O[𝓝 p] fun z => ‖z - p‖ ^ t

theorem AnalyticAt.vanishesToOrder_zero {g : E → ℂ} {p : E} (hg : AnalyticAt ℂ g p) :
    VanishesToOrder g p 0 := by
  simpa [VanishesToOrder] using hg.continuousAt.isBigO_one ℝ

theorem Asymptotics.IsBigO.norm_sub_pow_comp {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → ℂ} {φ : P → Q} {S : Set P} {T : Set Q} {p : P}
    {q : Q} {t : ℕ} (order : g =O[𝓝[T] q] fun z => ‖z - q‖ ^ t) (eq : φ p = q)
    (hφ : DifferentiableAt ℝ φ p)
    (mem : ∀ᶠ z in 𝓝[S] p, φ z ∈ T) : (g ∘ φ) =O[𝓝[S] p] fun z => ‖z - p‖ ^ t := by
  subst eq
  exact (order.comp_tendsto
    (tendsto_nhdsWithin_iff.2 ⟨hφ.continuousAt.continuousWithinAt, mem⟩)).trans
    ((hφ.isBigO_sub.norm_norm.pow t).mono nhdsWithin_le_nhds)

theorem VanishesToOrder.norm_le {g : E → F} {p z : E} {t : ℕ} {R M : ℝ} (hg : VanishesToOrder g p t)
    (differentiable : DifferentiableOn ℂ g (ball p R)) (bound : ∀ w ∈ ball p R, ‖g w‖ ≤ M)
    (hz : z ∈ ball p R) : ‖g z‖ ≤ M * (‖z - p‖ / R) ^ t := by
  cases t with
  | zero => simpa using bound z hz
  | succ n =>
    have value : g p = 0 := IsBigO.eq_zero_of_norm_pow hg n.succ_ne_zero
    have mapsTo : Set.MapsTo g (ball p R) (closedBall (g p) M) := fun w hw => by
      simpa [value] using bound w hw
    have littleO : (g · - g p) =o[𝓝 p] fun w => ‖w - p‖ ^ n := by
      simpa [value] using IsBigO.trans_isLittleO hg (isLittleO_pow_sub_pow_sub p n.lt_succ_self)
    simpa [value, dist_eq_norm] using
      Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO differentiable mapsTo littleO hz

theorem AnalyticAt.eventuallyEq_zero_of_forall_vanishesToOrder {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) (order : ∀ t, VanishesToOrder g p t) : g =ᶠ[𝓝 p] 0 := by
  obtain ⟨R, pos, M, holomorphic, le⟩ := SeveralVariables.exists_ball_norm_le
    (hg.eventually_analyticAt.mono fun _ ↦ AnalyticAt.differentiableAt)
  filter_upwards [ball_mem_nhds p pos] with z hz
  have bounds : Tendsto (fun t : ℕ ↦ M * (‖z - p‖ / R) ^ t) atTop (𝓝 (M * 0)) := .const_mul M <|
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) ((div_lt_one pos).2 (mem_ball_iff_norm.1 hz))
  simpa using ge_of_tendsto' bounds fun t ↦ (order t).norm_le holomorphic le hz

theorem AnalyticAt.vanishesToOrder_succ {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) {g : E → ℂ}
    {p : E} {t : ℕ} (hg : AnalyticAt ℂ g p) (zero : g p = 0)
    (partials : ∀ i, VanishesToOrder (fderiv ℂ g · (b i)) p t) : VanishesToOrder g p (t + 1) := by
  have differentiable : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z :=
    hg.eventually_analyticAt.mono fun _ ↦ AnalyticAt.differentiableAt
  obtain ⟨C, -, norm_le⟩ := b.exists_opNorm_le (F := ℂ)
  have derivative : fderiv ℝ g =O[𝓝 p] fun z ↦ ‖z - p‖ ^ t := calc
    fderiv ℝ g =O[𝓝 p] fderiv ℂ g :=
      .of_bound' <| differentiable.mono fun z hz ↦ by simp [hz.fderiv_restrictScalars ℝ]
    _ =O[𝓝 p] fun z i ↦ fderiv ℂ g z (b i) :=
      .of_bound C (.of_forall fun z ↦ norm_le (norm_nonneg _) (norm_le_pi_norm _))
    _ =O[𝓝 p] fun z ↦ ‖z - p‖ ^ t := isBigO_pi.2 partials
  have meanValue : g =O[𝓝 p] fun z ↦ ‖z - p‖ ^ (t + 1 : ℝ) :=
    isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero t.cast_nonneg
      (differentiable.mono fun z hz ↦ hz.restrictScalars ℝ) (mod_cast derivative) zero
  exact_mod_cast meanValue

open MvPolynomial in
theorem AnalyticAt.exists_vanishesToOrder_sub_eval {σ : Type*} [Fintype σ] {f : (σ → ℂ) → ℂ}
    {p : σ → ℂ} (hf : AnalyticAt ℂ f p) (t : ℕ) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ t ∧ VanishesToOrder (fun z ↦ f z - P.eval z) p
    (t + 1) := by
  classical
  obtain ⟨a, ha⟩ := hf
  let P := ∑ k ∈ .range (t + 1), ∑ j : Fin k →
      σ, a k (fun i ↦ Pi.single (j i) 1) • ∏ i, (X (j i) - C (p (j i)))
  have eval_eq (z) : P.eval z = a.partialSum (t + 1) (z - p) := by
    conv_rhs => rw [FormalMultilinearSeries.partialSum, pi_eq_sum_univ' (z - p)]
    simp [P, ContinuousMultilinearMap.map_sum, ContinuousMultilinearMap.map_smul_univ, mul_comm]
  refine ⟨P, totalDegree_finsetSum_le fun k hk ↦ totalDegree_finsetSum_le fun j _ ↦ ?_, ?_⟩
  · grw [totalDegree_smul_le, totalDegree_finsetProd, totalDegree_sub_C_le]
    simpa using hk
  · have remainder : (fun y ↦ f (p + y) - a.partialSum (t + 1) y) =O[𝓝 0] (‖·‖ ^ (t + 1)) :=
      ha.isBigO_sub_partialSum_pow (t + 1)
    have shift : Tendsto (· - p) (𝓝 p) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    simpa [eval_eq, Function.comp_def] using! remainder.comp_tendsto shift
