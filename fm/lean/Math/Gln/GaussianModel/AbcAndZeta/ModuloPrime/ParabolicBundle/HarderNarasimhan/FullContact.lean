import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Frobenius

open Filter Topology RankModule CatZeroCone EuclideanCone EuclideanCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

theorem Filter.Eventually.exists_embedding {α : Type*} [Infinite α] {P : α → Prop}
    (h : ∀ᶠ a in cofinite, P a) : ∃ t : ℕ ↪ α, ∀ i, P (t i) :=
  let t := (frequently_cofinite_iff_infinite.1 h.frequently).natEmbedding
  ⟨t.trans (.subtype _), fun i => (t i).2⟩

namespace ParabolicBundle

open LimitBundleFiltration

variable {K : Type} [Field K] {M : RankModule K} {ι : Type} [Fintype ι]

variable {p : ℕ} [Fact p.Prime] [IsPrimeFieldClosure K p] {ν : ι ↪ OnePoint K}
    (z : ι → M.Filtration)

local notation "h" => harderNarasimhanFiltration₂ ν z

section

variable {s : OnePoint K} (off : s ∉ Set.range ν)

local notation "μ" => Function.Embedding.optionElim ν s off

variable (I : Finset ι) (finite : ∀ v ∉ I, ν v = .infty) {t : ℝ≥0} (ne : t ≠ 0)
  (le : t * I.card ≤ 1 + t)
include finite ne le

local notation "added" z:max => fun v => Option.elim v (t • harderNarasimhanFibre ν z s) z

theorem smul_le_harderNarasimhanFibre_add_fibre {w : ι → M.Filtration} {R : ℕ}
    (jumps : ∀ v, (w v).HasIntegerJumps R) :
    (1 + t) • harderNarasimhanFibre ν w s ≤ harderNarasimhanFibre μ (added w) s := by
  refine (hasIntegerJumps_harderNarasimhanFibre ν s jumps).smul_le (by positivity) fun e => ?_
  set H := harderNarasimhanFibre ν w s
  set a : ℝ := (∑ _ : ι, R : ℕ) - e
  let Γ := parabolicSections ν w (fun _ => R) (e + 1)
  let D : ParabolicStructure M ι := ⟨ν, w, _, jumps⟩
  have values : H.step a = Γ.map (evalMatrix s _) := by
    simpa only [← harderNarasimhanFibre_eq_harderNarasimhanAt (p := p)] using!
      D.step_harderNarasimhanAt_of_notMem off e
  have slope (k : ℕ) : (t * a - k) / t ≤ a - k * (I.card - 1) := by
    rw [div_le_iff₀' (by positivity)]
    linear_combination (k : ℝ) * (mod_cast le : (t * I.card : ℝ) ≤ 1 + t)
  have weight : Γ ≤ parabolicSectionsAt s (t • H) (t * a) (e + 1) :=
    fun x hx => mem_parabolicSectionsAt.2 fun k lt => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ lt)
      have level : a - k * (I.card - 1) = ∑ _ : ι, (R : ℝ) - k * I.card - d := by
        simp [a]
        ring
      rw [step_smul ne]
      exact H.antitone_step ((slope k).trans_eq level)
        (jet_mem_step_harderNarasimhanFibre off finite (j := 0) hx nofun)
  let r (v : Option ι) : ℝ := v.elim (t * a) fun _ => R
  have sections : Γ ≤ parabolicSections μ (added w) r (e + 1) :=
    le_iInf (Option.rec weight (iInf_le _))
  have level : ∑ v, r v - e = (1 + t : ℝ≥0) * a := by
    simp [r, a]
    ring
  grw [values, sections, map_parabolicSections_le_step_harderNarasimhanFibre, level]

theorem harderNarasimhanFibre_add_fibre :
    harderNarasimhanFibre μ (added z) s = (1 + t) • harderNarasimhanFibre ν z s := by
  refine (eq_of_le_of_mean_le ?_
    (by simp [mean_smul, mean_harderNarasimhanFibre, add_mul, add_comm])).symm
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps => exact smul_le_harderNarasimhanFibre_add_fibre off I finite ne le jumps
  | scale =>
    filter_upwards [eventually_harderNarasimhanFibre_inv_smul (M := M) ν s,
      eventually_harderNarasimhanFibre_inv_smul (M := M) μ s] with k old new w inclusion
    let c := ((p : ℝ≥0) ^ k.factorial)⁻¹
    have data : added (c • w ·) = (c • (added w) ·) :=
      funext (Option.rec (by simp [c, old, smul_comm t]) fun _ => rfl)
    calc _ = c • (1 + t) • harderNarasimhanFibre ν w s := by rw [old, smul_comm]
      _ ≤ c • harderNarasimhanFibre μ (added w) s := smul_le_smul_of_le _ inclusion
      _ = _ := by rw [data, new]
  | closed =>
    have continuous : Continuous fun z : ι → M.Filtration => added z :=
      continuous_pi (Option.rec (by simp only [Option.elim]; fun_prop) continuous_apply)
    exact isClosed_le (by fun_prop) ((continuous_harderNarasimhanFibre ..).comp continuous)

include off in
theorem mul_norm_sq_le_localParabolicDegree :
    t * ‖h‖ ^ 2 ≤ localParabolicDegree s (t • harderNarasimhanFibre ν z s) h := by
  have dropped : harderNarasimhanFiltration₂ μ (Option.elim · 0 z) = h :=
    (harderNarasimhanFiltration₂_comp_of_eq_zero μ _ .some (by simp [Option.forall])).symm
  have norm_added : ‖harderNarasimhanFiltration₂ μ (added z)‖ = (1 + t) * ‖h‖ := by
    rw [← norm_harderNarasimhanFibre μ _ s, harderNarasimhanFibre_add_fibre z off I finite ne le]
    simp [EuclideanCone.norm_smul, norm_harderNarasimhanFibre]
  have contacts : ∑ v,
      (localParabolicDegree (μ v) ((added z) v) h - localParabolicDegree (μ v) (v.elim 0 z) h) =
      localParabolicDegree s (t • harderNarasimhanFibre ν z s) h := by
        simp [localParabolicDegree_zero_left]
  have distances : ∑ v, dist ((added z) v) (v.elim 0 z) = t * ‖h‖ := by
    simp [← EuclideanCone.norm_def, EuclideanCone.norm_smul, norm_harderNarasimhanFibre]
  have bound : ((1 + t) * ‖h‖) ^ 2 ≤
      ‖h‖ ^ 2 + 2 * localParabolicDegree s (t • harderNarasimhanFibre ν z s) h + (t * ‖h‖) ^ 2 := by
    simpa only [dropped, norm_added, contacts, distances] using
      norm_harderNarasimhanFiltration₂_sq_le μ (Option.elim · 0 z) (added z)
  linarith

end

theorem tendsto_meanHNFiltration {t : ℕ ↪ OnePoint K} (off : ∀ i, t i ∉ Set.range ν) :
    Tendsto (fun n : ℕ => meanHNFiltration (fun i : Fin (n ^ 2) => harderNarasimhanFibre ν z (t i))
      (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹) atTop (𝓝 h) := by
  refine Metric.tendsto_nhds.2 fun δ pos => ?_
  filter_upwards [eventually_gt_atTop (Fintype.card ι), (tendsto_const_div_atTop_nhds_zero_nat
    (h).degree).eventually_lt_const (half_pos (pow_pos pos 2))] with n large small
  have : NeZero n := ⟨large.ne_bot⟩
  let μ : Fin (n ^ 2) ↪ _ := Fin.valEmbedding.trans t
  let y (i) := harderNarasimhanFibre ν z (μ i)
  let η := meanHNFiltration y μ (n : ℝ≥0)⁻¹
  have short : ‖η‖ ≤ ‖h‖ :=
    norm_meanHNFiltration_le (by simp [NeZero.ne]) μ fun _ => (norm_harderNarasimhanFibre ..).le
  have node (i) : (n : ℝ≥0)⁻¹ * ‖h‖ ^ 2 ≤ localParabolicDegree (μ i) ((n : ℝ≥0)⁻¹ • y i) h :=
    mul_norm_sq_le_localParabolicDegree z (off i) .univ (by simp) (by simp [NeZero.ne])
      (le_add_right (inv_mul_le_one_of_le₀ (mod_cast large.le) zero_le))
  have test := calc ‖h‖ ^ 2 - (h).degree / n
    _ ≤ (n : ℝ)⁻¹ * parabolicDegree μ ((n : ℝ≥0)⁻¹ • y ·) h := by
        grw [parabolicDegree, ← node]
        simp [field]
    _ ≤ ⟪h, η⟫ := by
        grw [parabolicDegree_le_inner_harderNarasimhanFiltration₂ _ _ (isGradientOn_harderNarasimhanFiltration₂ ν z).mem]
        simp [η, meanHNFiltration, EuclideanCone.inner_smul_right, sq]
  refine lt_of_pow_lt_pow_left₀ 2 pos.le ?_
  calc dist η h ^ 2 = ‖η‖ ^ 2 + ‖h‖ ^ 2 - 2 * ⟪h, η⟫ := by rw [dist_sq_eq, inner_comm]
    _ < δ ^ 2 := by linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg η) short 2]

variable {z}

theorem harderNarasimhanFiltration₂_eq_of_eventually {κ : Type} [Fintype κ] {μ : κ ↪ OnePoint K}
    {y : κ → M.Filtration} (eq : harderNarasimhanFibre ν z =ᶠ[cofinite] harderNarasimhanFibre μ y) :
    h = harderNarasimhanFiltration₂ μ y :=
  let ⟨t, ht⟩ := (eq.and ((Set.finite_range ν).eventually_cofinite_notMem.and
    (Set.finite_range μ).eventually_cofinite_notMem)).exists_embedding
  tendsto_nhds_unique (tendsto_meanHNFiltration z (ht · |>.2.1)) <|
    (tendsto_meanHNFiltration y (ht · |>.2.2)).congr fun n => by simp [ht]

end ParabolicBundle
