import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.TransformationLaw
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Proj
open Filter Topology Rec
variable {𝕜 ι A U : Type} [NontriviallyNormedField 𝕜] [Fintype ι] {S N : ι → Type} [∀ i, NormedAddCommGroup (N i)]
  [∀ i, NormedSpace 𝕜 (N i)] [NormedCommRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [NormedAddCommGroup U] [NormedSpace 𝕜 U]

theorem null_prod {f : ∀ i, S i → ℝ} (h : ∀ i, Tendsto (f i) cofinite (𝓝 0)) :
    Tendsto (fun a : ∀ i, S i => ∏ i, f i (a i)) cofinite (𝓝 0) := by
  classical
  choose B hB using fun i => (h i).norm.bddAbove_range_of_cofinite
  rw [← coprodᵢ_cofinite, Filter.coprodᵢ, tendsto_iSup]
  intro i
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact ((h i).comp tendsto_comap).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨∏ j ∈ Finset.univ.erase i, B j, fun a =>
    (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hB j ⟨_, rfl⟩)⟩)

theorem multi_eq_zero (E : ContinuousMultilinearMap 𝕜 N U) {T : ∀ i, Set (N i)} (d : ∀ i, Dense (Submodule.span 𝕜 (T i) : Set (N i)))
    (h : ∀ α, (∀ i, α i ∈ T i) → E α = 0) : ∀ α, E α = 0 := by
  classical
  refine (dense_pi .univ fun i _ => d i).induction (fun α m => ?_) (isClosed_eq E.cont continuous_const)
  choose n c v e using fun i => Submodule.mem_span_set'.1 (m i trivial)
  rw [← funext e, E.map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [E.map_smul_univ, h _ fun i => (v i _).2, smul_zero]

omit [NormOneClass A] in
theorem exists_diff (Λ : A →L[𝕜] ContinuousMultilinearMap 𝕜 N U) (T : A →L[𝕜] A) (S : ∀ i, N i →L[𝕜] N i) :
    ∃ Λ' : A →L[𝕜] ContinuousMultilinearMap 𝕜 N U, ∀ φ α, Λ' φ α = Λ (T φ) (fun i => S i (α i)) - Λ φ α :=
  ⟨(ContinuousMultilinearMap.compContinuousLinearMapL S).comp (Λ.comp T) - Λ, fun _ _ => rfl⟩

variable [IsUltrametricDist U] [CompleteSpace U]

theorem exists_form (I : (∀ i, S i) → A →ₗ[𝕜] U) (hI : ∀ a φ, ‖I a φ‖ ≤ ‖φ‖) (c : ∀ i, S i → N i →ₗ[𝕜] A)
    (hc : ∀ i a α, ‖c i a α‖ ≤ ‖α‖) (null : ∀ i α, Tendsto (fun a => ‖c i a α‖) cofinite (𝓝 0)) :
    ∃ Λ : A →L[𝕜] ContinuousMultilinearMap 𝕜 N U, ∀ φ α, HasSum (fun a => I a (φ * ∏ i, c i (a i) (α i))) (Λ φ α) := by
  have le : ∀ φ (α : ∀ i, N i) a, ‖I a (φ * ∏ i, c i (a i) (α i))‖ ≤ ‖φ‖ * ∏ i, ‖c i (a i) (α i)‖ := fun φ α a =>
    (hI _ _).trans (norm_mul_le_of_le le_rfl (Finset.norm_prod_le _ _))
  let T (a : ∀ i, S i) := (MultilinearMap.mkPiAlgebra 𝕜 ι A).compLinearMap fun i => c i (a i)
  have s : ∀ φ α, ∃ y, HasSum (fun a => I a (φ * T a α)) y := fun φ α => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (le φ α) (by simpa using (null_prod fun i => null i (α i)).const_mul ‖φ‖))
  choose l hl using s
  let m (φ) : MultilinearMap 𝕜 N U := ⟨l φ, fun α i x y => (hl _ _).unique (((hl _ _).add (hl _ _)).congr_fun (by simp [mul_add])),
    fun α i r x => (hl _ _).unique (((hl _ _).const_smul r).congr_fun (by simp))⟩
  refine ⟨MultilinearMap.mkContinuousLinear ⟨⟨m, fun a b => MultilinearMap.ext fun α =>
    (hl _ _).unique (((hl _ _).add (hl _ _)).congr_fun (by simp [add_mul]))⟩, fun r a => MultilinearMap.ext fun α =>
    (hl _ _).unique (((hl _ _).const_smul r).congr_fun (by simp))⟩ 1 fun φ α => ?_, hl⟩
  change ‖l φ α‖ ≤ _
  rw [← (hl φ α).tsum_eq, one_mul]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun a => (le φ α a).trans (by gcongr; apply hc)

theorem hasSum_multi (E : ContinuousMultilinearMap 𝕜 N U) {v : ∀ i, S i → N i} {α : ∀ i, N i} (h : ∀ i, HasSum (v i) (α i)) :
    HasSum (fun a : ∀ i, S i => E fun i => v i (a i)) (E α) := by
  classical
  obtain ⟨y, s⟩ : Summable fun a : ∀ i, S i => E fun i => v i (a i) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun a => E.le_opNorm _) (by
      simpa using (null_prod fun i => tendsto_norm_zero.comp (h i).summable.tendsto_cofinite_zero).const_mul ‖E‖))
  have t : Tendsto (Fintype.piFinset (δ := S)) (Filter.pi fun _ => atTop) atTop := tendsto_atTop.2 fun b =>
    (eventually_pi fun i => eventually_ge_atTop (b.image (· i))).mono fun s k a m =>
      Fintype.mem_piFinset.2 fun i => k i (Finset.mem_image_of_mem _ m)
  refine tendsto_nhds_unique (Tendsto.comp s t) (((E.coe_continuous.tendsto α).comp
    (tendsto_pi_nhds.2 fun i => Tendsto.comp (h i) (tendsto_eval_pi (fun i => (atTop : Filter (Finset (S i)))) i))).congr
    fun s => E.map_sum_finset v s) ▸ s

theorem exists_coeffs {p : ℕ} [Fact p.Prime] {κ X : Type} [TopologicalSpace X] [CompactSpace X] (P : X → M p κ →L[ℂ_[p]] M p κ)
    (n : ∀ x α, ‖P x α‖ ≤ ‖α‖) (ct : ∀ α, Continuous (P · α)) : ∃ c : Rec.Pole p κ → M p κ →ₗ[ℂ_[p]] C(X, ℂ_[p]),
      (∀ a α x, c a α x = P x α a) ∧ (∀ a α, ‖c a α‖ ≤ ‖α‖) ∧ ∀ α, Tendsto (fun a => ‖c a α‖) cofinite (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c : Rec.Pole p κ → M p κ →ₗ[ℂ_[p]] C(X, ℂ_[p]), ∀ a α x, c a α x = P x α a :=
    ⟨fun a => ⟨⟨fun α => ⟨fun x => P x α a, (Symb.ev a).continuous.comp (ct α)⟩, 
      fun α β => ContinuousMap.ext fun x => DFunLike.congr_fun ((P x).map_add α β) a⟩,
      fun c α => ContinuousMap.ext fun x => DFunLike.congr_fun ((P x).map_smul c α) a⟩,
      fun _ _ _ => rfl⟩
  refine ⟨c, hc, fun a α => (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => hc a α x ▸ M.norm_le_iff.1 (n x α) a,
    fun α => Metric.tendsto_nhds.2 fun ε e => ?_⟩
  obtain ⟨t, -, fin, cov⟩ := (isCompact_range (ct α)).finite_cover_balls e
  filter_upwards [fin.eventually_all.2 fun β _ => Metric.tendsto_nhds.1 (M.tendsto β) ε e] with a ha
  rw [dist_zero_right, norm_norm, ContinuousMap.norm_lt_iff _ e]
  intro x
  obtain ⟨β, m, d⟩ := Set.mem_iUnion₂.1 (cov ⟨x, rfl⟩)
  rw [hc, ← dist_zero_right]
  refine (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt ?_ (ha β m))
  rw [dist_eq_norm]; exact (Symb.apply_le (P x α - β) a).trans_lt (mem_ball_iff_norm.1 d)

end ArtinSoluble.C.Zeta.Flip.Proj
