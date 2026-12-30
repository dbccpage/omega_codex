import Gln.GaussianModel.ArthurParameters.SquareIntegrable.StepFunctions

noncomputable section

namespace ArthurParameters.Square

open RamanujanBound MeasureTheory Filter Topology

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type} [Group Γ] [MulAction Γ Ω] {τ τ' : Ω ≃ᵐ Ω}

theorem _root_.ArthurParameters.IsSymmetry.refl : IsSymmetry 𝒞 Γ (.refl Ω) := ⟨.id _, fun _ => .rfl, fun _ _ => rfl⟩

theorem _root_.ArthurParameters.IsSymmetry.trans (s : IsSymmetry 𝒞 Γ τ) (t : IsSymmetry 𝒞 Γ τ') : IsSymmetry 𝒞 Γ (τ.trans τ') :=
  ⟨t.1.comp s.1, fun B => (s.2 _).trans (t.2 B), by simp [s.3, t.3]⟩

def _root_.ArthurParameters.IsSymmetry.step (s : IsSymmetry 𝒞 Γ τ) : Step 𝒞 →ₗ[ℂ] Step 𝒞 :=
  ⟨⟨fun f => .mk (step_comap f.isStep fun B => (s.colours B).2), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem fn_step (s : IsSymmetry 𝒞 Γ τ) (f ω) : (s.step f).fn ω = f.fn (τ ω) := rfl

theorem exists_shortest {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {K : Set V} (n : K.Nonempty) (c : IsClosed K)
    (h : Convex ℝ K) : ∃ u ∈ K, ∀ v ∈ K, ‖v‖ = ‖u‖ → v = u := by
  obtain ⟨u, m, e⟩ := exists_norm_eq_iInf_of_complete_convex n c.isComplete h 0
  refine ⟨u, m, fun v m' l => ?_⟩
  have := (norm_eq_iInf_iff_real_inner_le_zero h m).1 e v m'
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
  have : ‖u - v‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real, l]; linarith
  exact Eq.symm (by simpa [sub_eq_zero] using this)

variable (Γ) [IsSymmetric 𝒞 Γ]

theorem exists_mean {J : Type} [Fintype J] (h : J → Step 𝒞) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (n : Type) (_ : Fintype n) (w : n → ℝ) (τ : n → Ω ≃ᵐ Ω), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, IsSymmetry 𝒞 Γ (τ i)) ∧
      ∑ j, 𝒞.μ.real {ω | ε ≤ ‖∑ i, w i * (h j).fn (τ i ω) - ∫ ω, (h j).fn ω ∂𝒞.μ‖} ≤ η := by
  let L : (J → Step 𝒞) →ₗ[ℝ] PiLp 2 fun _ : J => Lp ℂ 2 𝒞.μ := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ (Step.toLp.restrictScalars ℝ).compLeft J
  let O := convexHull ℝ {g | ∃ (τ : _) (s : IsSymmetry 𝒞 Γ τ), s.step ∘ h = g}
  have convex : Convex ℝ O := convex_convexHull ..
  obtain ⟨u, m, unique⟩ := exists_shortest (K := closure (L '' O)) ⟨_, subset_closure ⟨_, subset_convexHull _ _ ⟨_, .refl, rfl⟩, rfl⟩⟩ isClosed_closure
    (convex.linear_image L).closure
  obtain ⟨v, e, t⟩ := mem_closure_iff_seq_limit.1 m
  choose g mem e using e
  obtain rfl := funext e
  replace t (j) : Tendsto (fun n => (g n j).toLp) atTop (𝓝 (u j)) := ((PiLp.continuous_apply 2 _ j).tendsto u).comp t
  have const (j) : u j =ᵐ[𝒞.μ] fun _ => ∫ ω, (h j).fn ω ∂𝒞.μ := by
    obtain ⟨c, e⟩ := IsSymmetric.out (𝒞 := 𝒞) (Γ := Γ) (u j) ⟨Lp.memLp _, fun ε pos => by
      obtain ⟨n, l⟩ := (EMetric.tendsto_nhds.1 (t j) ε pos).exists
      rw [edist_comm, Lp.edist_def] at l
      exact ⟨_, (g n j).isStep, (eLpNorm_congr_ae (EventuallyEq.rfl.sub (g n j).coe_toLp)).symm.trans_lt l⟩⟩ fun τ s => by
      have := unique (.toLp 2 fun j => Lp.compMeasurePreserving τ s.1 (u j)) (mem_closure_of_tendsto (((PiLp.continuous_toLp 2 _).tendsto _).comp
        (tendsto_pi_nhds.2 fun j => ((Lp.isometry_compMeasurePreserving s.1).continuous.tendsto _).comp (t j))) (.of_forall fun n =>
          ⟨s.step ∘ g n, convexHull_min (by rintro _ ⟨_, s', rfl⟩; exact subset_convexHull _ _ ⟨_, s.trans s', rfl⟩)
            (convex.linear_preimage ((s.step.restrictScalars ℝ).compLeft J)) (mem n), rfl⟩)) (by simp [PiLp.norm_eq_of_L2])
      exact (Lp.coeFn_compMeasurePreserving _ s.1).symm.trans (.of_eq congr(⇑($this j)))
    obtain ⟨φ, hφ⟩ : ∃ φ : Lp ℂ 2 𝒞.μ →L[ℂ] ℂ, ∀ f, φ f = ∫ ω, f ω ∂𝒞.μ :=
      ⟨innerSL ℂ (indicatorConstLp 2 .univ (measure_ne_top _ _) 1), fun f => (L2.inner_indicatorConstLp_one ..).trans (by simp)⟩
    have this (n) : φ (g n j).toLp = ∫ ω, (h j).fn ω ∂𝒞.μ := convexHull_min (by
      rintro _ ⟨τ, s, rfl⟩; exact (hφ _).trans ((integral_congr_ae (Step.coe_toLp _)).trans (s.1.integral_comp' (h j).fn)))
      ((convex_singleton (∫ ω, (h j).fn ω ∂𝒞.μ)).linear_preimage ((φ.1 ∘ₗ Step.toLp ∘ₗ LinearMap.proj (φ := fun _ => Step 𝒞) j).restrictScalars ℝ)) (mem n)
    rw [← tendsto_nhds_unique (((φ.2.tendsto _).comp (t j)).congr this) tendsto_const_nhds]
    simpa [hφ, integral_congr_ae e] using e
  obtain ⟨n, l⟩ := ((tendsto_finsetSum .univ fun j _ => tendstoInMeasure_iff_measureReal_norm.1
    ((tendstoInMeasure_of_tendsto_Lp (t j)).congr (fun _ => Step.coe_toLp _) (const j)) ε hε).eventually_le_const (u := η) (by simpa)).exists
  obtain ⟨ι, _, w, z, pos, one, m, e⟩ := mem_convexHull_iff_exists_fintype.1 (mem n)
  choose τ s m using m
  exact ⟨ι, ‹_›, w, τ, pos, one, s, by simpa [← e, ← m] using l⟩

theorem exists_translates [𝒞.Invariant Γ] {J : Type} [Fintype J] (f : J → Step 𝒞) {η : ℝ} (hη : 0 < η) :
    ∃ (n : Type) (_ : Fintype n) (Φ : Step 𝒞 →ₗ[ℂ] Ω → EuclideanSpace ℂ n), (∀ f, 𝒞.IsStep (Φ f)) ∧ (∀ γ f ω, Φ (Step.rep 𝒞 Γ γ f) ω = Φ f (γ⁻¹ • ω)) ∧
      (∀ f c, (∀ ω, ‖f.fn ω‖ ≤ c) → ∀ ω, ‖Φ f ω‖ ≤ c) ∧ ∃ B ∈ 𝒞.sets, 𝒞.μ.real B ≤ η ∧ ∀ j, ∀ ω ∉ B, |‖Φ (f j) ω‖ - ‖f j‖| ≤ η := by
  classical
  obtain ⟨n, _, w, τ, pos, one, s, small⟩ := exists_mean Γ (fun j => .mk ((f j).isStep.comp fun z => ((‖z‖ ^ 2 : ℝ) : ℂ))) (sq_pos_of_pos hη) hη
  let Φ : Step 𝒞 →ₗ[ℂ] Ω → EuclideanSpace ℂ n :=
    ⟨⟨fun f ω => .toLp 2 fun i => √(w i) * f.fn (τ i ω), fun _ _ => by ext; simp [mul_add]⟩, fun _ _ => by ext; simp [mul_left_comm]⟩
  have step (f) : 𝒞.IsStep (Φ f) := by
    have := sum_mem (S := steps 𝒞 (EuclideanSpace ℂ n)) (t := .univ) fun i _ => ((s i).step f).isStep.comp fun z => EuclideanSpace.single i (√(w i) * z)
    change Φ f ∈ steps 𝒞 _
    convert this; ext; simp [Φ]
  have norm (f ω) : ‖Φ f ω‖ ^ 2 = ∑ i, w i * ‖f.fn (τ i ω)‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Φ, mul_pow, pos]
  refine ⟨n, ‹_›, Φ, step, by simp [Φ, (s _).comm], fun f c b ω => ?_, ⋃ j, Φ (f j) ⁻¹' {v | η < |‖v‖ - ‖f j‖|},
    𝒞.sets.iSup_mem fun j => (step _).mem _, (measureReal_iUnion_fintype_le _).trans (le_trans ?_ small), fun j ω n => by simp at n; exact n j⟩
  · refine le_of_sq_le_sq ?_ ((norm_nonneg _).trans (b ω))
    rw [norm, ← one_mul (c ^ 2), ← one, Finset.sum_mul]
    gcongr; exacts [pos _, b _]
  refine Finset.sum_le_sum fun j _ => measureReal_mono fun ω (l : η < _) => ?_
  simp only [Set.mem_ofPred, Step.fn_mk, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub, ← norm, ← Step.norm_sq]
  rw [Complex.norm_real, sq_sub_sq, norm_mul, sq]
  exact mul_le_mul (l.le.trans ((abs_sub ..).trans (by simpa using le_abs_self _))) l.le hη.le (norm_nonneg _)

end ArthurParameters.Square
