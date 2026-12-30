import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Translates

noncomputable section

namespace ArthurParameters.Square

open RamanujanBound MeasureTheory Filter Topology Finsupp
open scoped Pointwise

variable {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) {Γ ι : Type} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] {ε : ℝ}

theorem exists_isStep_cutoff {S : Finset Γ} (one : 1 ∈ S) (w : ℕ) : ∃ K : ℕ, ∀ B ∈ 𝒞.sets, ∃ u : Ω → ℝ, 𝒞.IsStep u ∧ ∫ ω, u ω ∂𝒞.μ ≤ K * 𝒞.μ.real B ∧
    (∀ ω, 0 ≤ u ω ∧ u ω ≤ w ∧ (ω ∈ B → u ω = w)) ∧ ∀ ω, ∀ γ ∈ S, u ω ≤ u (γ • ω) + 1 := by
  classical
  induction w with
  | zero => exact ⟨0, fun _ _ => ⟨_, .const 0, by simp⟩⟩
  | succ w ih =>
    obtain ⟨K, ih⟩ := ih
    refine ⟨K * S.card + 1, fun B m => ?_⟩
    obtain ⟨u, s, int, b, slow⟩ := ih (⋃ γ ∈ S, γ • B) (𝒞.sets.biSup_mem S.finite_toSet fun γ _ => Colours.Invariant.smul_mem γ B m)
    have mem (ω γ) (h : γ ∈ S) (m : ω ∈ B) : u (γ • ω) = w := (b _).2.2 (Set.mem_biUnion h (Set.smul_mem_smul_set m))
    have s' := Colours.IsStep.indicator (𝒞 := 𝒞) ⟨B, m⟩ (1 : ℝ)
    refine ⟨_, s.comp₂ s' (· + ·), ?_, fun ω => ?_, fun ω γ h => ?_⟩
    · have : 𝒞.μ.real (⋃ γ ∈ S, γ • B) ≤ S.card * 𝒞.μ.real B :=
        (measureReal_biUnion_finset_le ..).trans (by simp [Measure.real, Colours.Invariant.measure_smul _ B m])
      rw [integral_add (integrable_step s) (integrable_step s'), integral_indicator_const _ (𝒞.measurable _ m)]
      grw [int, this]; simp [add_mul, mul_assoc]
    · have := one_smul Γ ω ▸ mem ω 1 one
      obtain ⟨_, _, -⟩ := b ω
      simp only [Set.indicator_apply]; push_cast; clear ih b slow mem int; grind
    · have := mem ω γ h
      have := slow ω γ h
      obtain ⟨_, _, -⟩ := b ω
      simp only [Set.indicator_apply]; clear ih b slow mem int; grind

theorem exists_cutoff (S : Finset Γ) (pos : 0 < ε) : ∃ η > 0, ∀ B ∈ 𝒞.sets, 𝒞.μ.real B ≤ η → ∃ r : Ω → ℝ, 𝒞.IsStep r ∧ 1 - ε ≤ ∫ ω, r ω ∂𝒞.μ ∧
    ∀ ω, 0 ≤ r ω ∧ r ω ≤ 1 ∧ (ω ∈ B → r ω = 0) ∧ ∀ γ ∈ S, |r (γ⁻¹ • ω) - r ω| ≤ ε := by
  classical
  obtain ⟨w, l⟩ := exists_nat_one_div_lt pos
  obtain ⟨K, h⟩ := exists_isStep_cutoff 𝒞 (Finset.mem_insert_self 1 (S ∪ S⁻¹)) (w + 1)
  obtain ⟨η, hη, k⟩ := exists_pos_mul_lt one_pos (K : ℝ)
  refine ⟨η, hη, fun B m small => ?_⟩
  obtain ⟨u, s, int, b, slow⟩ := h B m
  obtain ⟨c, p, l, e⟩ : ∃ c > 0, c < ε ∧ c * (w + 1 : ℕ) = 1 := ⟨_, by positivity, l, by push_cast; field_simp⟩
  refine ⟨_, s.comp (1 - c * ·), ?_, fun ω => ?_⟩
  · rw [integral_sub (integrable_const _) ((integrable_step s).const_mul _), integral_const_mul]
    grw [int, small, k]; simp; linarith
  obtain ⟨a, b, z⟩ := b ω
  refine ⟨by nlinarith, by nlinarith, fun m => by rw [z m, e, sub_self], fun γ m => ?_⟩
  have := slow ω γ⁻¹ (by simp [m])
  have := smul_inv_smul γ ω ▸ slow (γ⁻¹ • ω) γ (by simp [m])
  rw [abs_le]; constructor <;> nlinarith

structure Model {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ Γ M) where
  N : ℕ
  map : M →ₗ[ℝ] Ω → EuclideanSpace ℝ (Fin N)
  step (m) : 𝒞.IsStep (map m)
  comm (γ m) : map (σ γ m) = fun ω => map m (γ⁻¹ • ω)

def Bound {M κ κ' : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ Γ M) (a : M) (m : κ → M) (r : κ' → M) (δ W : ℝ) : Prop :=
  ∀ (Φ : Model 𝒞 σ) c c', (∀ j ω, ‖Φ.map (m j) ω‖ ≤ c) → (∀ l ω, ‖Φ.map (r l) ω‖ ≤ c') → ∫ ω, ‖Φ.map a ω‖ ∂𝒞.μ ≤ δ * c + W * c'

variable (Γ ι) in
def free : Representation ℂ Γ (Γ × ι →₀ ℂ) :=
  ⟨⟨fun γ => lmapDomain ℂ ℂ fun x => (γ * x.1, x.2), by ext : 2; simp⟩, fun _ _ => by ext : 2; simp [mul_assoc]⟩

@[simp] theorem free_single (γ x a) : free Γ ι γ (single x a) = single (γ * x.1, x.2) a := mapDomain_single

variable {𝒞}

omit [𝒞.Invariant Γ] in
theorem exists_model {M n : Type} [AddCommGroup M] [Module ℂ M] [Fintype n] {σ : Representation ℂ Γ M} (Φ : M →ₗ[ℂ] Ω → EuclideanSpace ℂ n)
    (s : ∀ m, 𝒞.IsStep (Φ m)) (c : ∀ γ ω m, Φ (σ γ m) ω = Φ m (γ⁻¹ • ω)) : ∃ Ψ : Model 𝒞 σ, ∀ m ω, ‖Ψ.map m ω‖ = ‖Φ m ω‖ :=
  let e := (stdOrthonormalBasis ℝ (EuclideanSpace ℂ n)).repr
  ⟨⟨_, e.toLinearMap.compLeft Ω ∘ₗ Φ.restrictScalars ℝ, fun m => (s m).comp e, fun _ _ => funext fun _ => congrArg e (c ..)⟩, fun _ _ => e.norm_map _⟩

variable [IsSymmetric 𝒞 Γ]

theorem exists_flat {J : Type} [Fintype J] (f : ι → Step 𝒞) (a : J → Γ × ι →₀ ℂ) (pos : 0 < ε) : ∃ Φ : Model 𝒞 (free Γ ι), ∀ j,
    (∀ ω, ‖Φ.map (a j) ω‖ ≤ ‖row (Step.rep 𝒞 Γ) f (a j)‖ + ε) ∧ ‖row (Step.rep 𝒞 Γ) f (a j)‖ - ε ≤ ∫ ω, ‖Φ.map (a j) ω‖ ∂𝒞.μ := by
  classical
  choose c hc using fun i => (f i).isStep.bounded
  let g (j) := row (Step.rep 𝒞 Γ) f (a j)
  let C (j) := ∑ x ∈ (a j).support, ‖a j x‖ * c x.2
  obtain ⟨δ, l, (hδ : 0 < δ)⟩ := ((nhdsWithin_le_nhds (s := .Ioi 0) (eventually_all.2 fun j =>
    ((continuous_mul_const (1 + C j + ‖g j‖)).tendsto' 0 0 (zero_mul _)).eventually_le_const pos) |> Eventually.and) self_mem_nhdsWithin).exists
  obtain ⟨η, hη, cut⟩ := exists_cutoff 𝒞 (Finset.univ.biUnion fun j => (a j).support.image Prod.fst) hδ
  obtain ⟨n, _, Φ, step, comm, sup, B, m, small, near⟩ := exists_translates Γ g (lt_min hη hδ)
  obtain ⟨r, s, int, hr⟩ := cut B m (small.trans (min_le_left ..))
  let F : (Γ × ι →₀ ℂ) →ₗ[ℂ] Ω → EuclideanSpace ℂ n := linearCombination ℂ fun x ω => r (x.1⁻¹ • ω) • Φ (f x.2) (x.1⁻¹ • ω)
  obtain ⟨Ψ, e⟩ := exists_model (σ := free Γ ι) F (fun _ => (steps 𝒞 _).sum_mem fun x _ => (steps 𝒞 _).smul_mem _
    (step_comap (s.comp₂ (step _) (· • ·)) (Colours.preimage_smul_mem x.1⁻¹))) fun γ ω m => by
      induction m using Finsupp.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [map_add, Pi.add_apply, a, b]
      | single => simp [F, mul_smul]
  refine ⟨Ψ, fun j => ?_⟩
  have key (ω) : |‖Ψ.map (a j) ω‖ - r ω * ‖g j‖| ≤ δ * C j + δ := by
    obtain ⟨p, one, zero, slow⟩ := hr ω
    rw [e]
    refine (abs_sub_le _ ‖r ω • Φ (g j) ω‖ _).trans (add_le_add ((abs_norm_sub_norm_le ..).trans ?_) ?_)
    · simp only [F, g, C, row, linearCombination_apply, Finsupp.sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, comm, Finset.smul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun x m => ?_
      rw [smul_comm (r ω), ← smul_sub, ← sub_smul, norm_smul, norm_smul, mul_left_comm δ]
      gcongr _ * (?_ * ?_)
      exacts [slow _ (Finset.mem_biUnion.2 ⟨j, by simp, Finset.mem_image_of_mem _ m⟩), sup _ _ (hc _) _]
    · by_cases m : ω ∈ B
      · simp [zero m, hδ.le]
      rw [norm_smul_of_nonneg p, ← mul_sub, abs_mul, abs_of_nonneg p]
      exact (mul_le_of_le_one_left (abs_nonneg _) one).trans ((near j ω m).trans (min_le_right ..))
  have p := norm_nonneg (g j)
  refine ⟨fun ω => by nlinarith [(abs_le.1 (key ω)).2, l j, (hr ω).2.1], ?_⟩
  have := integral_mono ((integrable_step s).mul_const ‖g j‖) ((integrable_step (Ψ.step (a j))).norm.add (integrable_const (δ * C j + δ)))
    fun ω => by dsimp; linarith [(abs_le.1 (key ω)).1]
  rw [integral_add' (integrable_step (Ψ.step _)).norm (integrable_const _), integral_mul_const] at this
  simp at this
  nlinarith [l j]

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : Γ × ι →₀ ℂ} {m : κ → Γ × ι →₀ ℂ} {r : κ' → Γ × ι →₀ ℂ} {δ W : ℝ}
  (h : Bound 𝒞 (free Γ ι) a m r δ W)
include h

theorem Bound.step (f) :
    ‖row (Step.rep 𝒞 Γ) f a‖ ≤ δ * √(∑ j, ‖row (Step.rep 𝒞 Γ) f (m j)‖ ^ 2) + W * √(∑ l, ‖row (Step.rep 𝒞 Γ) f (r l)‖ ^ 2) := by
  have up {κ : Type} [Fintype κ] (v : κ → ℝ) (j) : v j ≤ √(∑ j, v j ^ 2) :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ j))
  have lim (x y z : ℝ) (h : ∀ ε > 0, x - ε ≤ δ * (y + ε) + W * (z + ε)) : x ≤ δ * y + W * z := le_of_forall_pos_le_add fun _ p =>
    let ⟨ε, p, l⟩ := exists_pos_mul_lt p (1 + δ + W); by linarith [h ε p]
  refine lim _ _ _ fun ε pos => ?_
  obtain ⟨Φ, b⟩ := exists_flat (J := Option _) f (·.elim a (Sum.elim m r)) pos
  exact (b none).2.trans (h Φ _ _ (fun j ω => ((b (some (.inl j))).1 ω).trans (add_le_add (up (‖row _ f <| m ·‖) j) le_rfl))
    fun j ω => ((b (some (.inr j))).1 ω).trans (add_le_add (up (‖row _ f <| r ·‖) j) le_rfl))

theorem Bound.weak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : Representation ℂ Γ H} (w : WeaklyContained 𝒞 ρ) (f) :
    ‖row ρ f a‖ ^ 2 ≤ 2 * δ ^ 2 * ∑ j, ‖row ρ f (m j)‖ ^ 2 + 2 * W ^ 2 * ∑ l, ‖row ρ f (r l)‖ ^ 2 := by
  have := (weaklyContained_iff.1 w).nonneg Step.norm_rep (J := Option _) (·.elim (-1) (Sum.elim (fun _ => 2 * δ ^ 2) fun _ => 2 * W ^ 2))
    (·.elim a (Sum.elim m r))
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum] at this
  refine sub_nonneg.1 ((this (fun f => ?_) f).trans_eq (by ring))
  have (x y z : ℝ) (_ : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (l : x ≤ δ * √y + W * √z) : 0 ≤ -1 * x ^ 2 + (2 * δ ^ 2 * y + 2 * W ^ 2 * z) := by
    rw [← Real.sq_sqrt hy, ← Real.sq_sqrt hz]; nlinarith [sq_nonneg (δ * √y - W * √z)]
  exact this _ _ _ (by positivity) (by positivity) (by positivity) (h.step f)

end ArthurParameters.Square
