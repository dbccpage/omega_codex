import Mathlib

open Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Spec
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem mem_closure_of_parseval (W : Submodule ℂ H) (e : ℕ → ℕ → H) (he : ∀ n i, e n i ∈ W)
    (B : ∀ y ∈ W, ∀ n, ∑' i, ‖⟪y, e n i⟫_ℂ‖ₑ ^ 2 ≤ ‖y‖ₑ ^ 2) {x : H}
    (hx : ‖x‖ₑ ^ 2 ≤ liminf (fun n => ∑' i, ‖⟪x, e n i⟫_ℂ‖ₑ ^ 2) atTop) : x ∈ W.topologicalClosure := by
  set U := W.topologicalClosure
  have B' : ∀ y ∈ U, ∀ n, ∑' i, ‖⟪y, e n i⟫_ℂ‖ₑ ^ 2 ≤ ‖y‖ₑ ^ 2 := fun y hy n => by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have c : IsClosed {y : H | ∑ i ∈ s, ‖⟪y, e n i⟫_ℂ‖ₑ ^ 2 ≤ ‖y‖ₑ ^ 2} :=
      isClosed_le (continuous_finsetSum _ fun i _ => (ENNReal.continuous_pow 2).comp (continuous_enorm.comp (continuous_id.inner continuous_const)))
        ((ENNReal.continuous_pow 2).comp continuous_enorm)
    exact c.closure_subset_iff.2 (fun y hy => (ENNReal.sum_le_tsum s).trans (B y hy n)) hy
  have e1 : ∀ n i, ⟪x, e n i⟫_ℂ = ⟪U.starProjection x, e n i⟫_ℂ := fun n i => by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (W.le_topologicalClosure (he n i))]
  have h1 : ‖x‖ₑ ^ 2 ≤ ‖U.starProjection x‖ₑ ^ 2 := by
    refine hx.trans (liminf_le_of_frequently_le' (.of_forall fun n => ?_))
    simp only [e1]
    exact B' _ (U.starProjection_apply_mem x) n
  have h2 : ‖x‖ ^ 2 ≤ ‖U.starProjection x‖ ^ 2 := by
    have := ENNReal.toReal_mono (by finiteness) h1
    simpa using this
  have h3 := Submodule.norm_sq_eq_add_norm_sq_starProjection x U
  have h4 : Uᗮ.starProjection x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (by positivity)))
  rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at h4
  rw [h4]; exact U.starProjection_apply_mem x

variable {D B ι : Type} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

theorem exists_ext (E : D →ₗ[ℂ] H) (T : D →ₗ[ℂ] B) {C : ℝ} (hT : ∀ f, ‖T f‖ ≤ C * ‖E f‖) : ∃ T' : H →L[ℂ] B, ∀ f, T' (E f) = T f := by
  set U := (LinearMap.range E).topologicalClosure
  have m (f) : E f ∈ U := Submodule.le_topologicalClosure _ ⟨f, rfl⟩
  have d : DenseRange (E.codRestrict U m) := by
    rw [DenseRange, Subtype.dense_iff]
    refine closure_mono ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨_, ⟨f, rfl⟩, rfl⟩
  refine ⟨T.extendOfNorm (E.codRestrict U m) ∘L U.orthogonalProjectionOnto, fun f => ?_⟩
  rw [ContinuousLinearMap.comp_apply, show U.orthogonalProjectionOnto (E f) = E.codRestrict U m f from
    U.orthogonalProjectionOnto_mem_subspace_eq_self (E.codRestrict U m f)]
  exact LinearMap.extendOfNorm_eq d ⟨C, hT⟩ f

theorem split (E : D →ₗ[ℂ] H) (T : D →ₗ[ℂ] B) {C : ℝ} (hT : ∀ f, ‖T f‖ ≤ C * ‖E f‖) (V : ι → Submodule ℂ D)
    (orth : ∀ i j, i ≠ j → ∀ f ∈ V i, ∀ g ∈ V j, ⟪E f, E g⟫_ℂ = 0) (W : ι → Set B) (cl : ∀ i, IsClosed (W i)) (hW : ∀ i, ∀ f ∈ V i, T f ∈ W i)
    {Φ : D} (hΦ : E Φ ∈ (⨆ i, (V i).map E).topologicalClosure) : ∃ φ : ι → B, (∀ i, φ i ∈ W i) ∧ HasSum φ (T Φ) := by
  obtain ⟨T', hT'⟩ := exists_ext E T hT
  let U (i : ι) : Submodule ℂ H := ((V i).map E).topologicalClosure
  have O : OrthogonalFamily ℂ (fun i => U i) fun i => (U i).subtypeₗᵢ := by
    refine OrthogonalFamily.of_pairwise fun i j h => ?_
    have o : (V i).map E ⟂ (V j).map E := by
      rw [Submodule.isOrtho_iff_inner_eq]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
      exact orth i j h f hf g hg
    have o' : U i ⟂ (V j).map E := Submodule.topologicalClosure_minimal _ o (Submodule.isClosed_orthogonal _)
    exact Submodule.IsOrtho.symm (Submodule.topologicalClosure_minimal _ o'.symm (Submodule.isClosed_orthogonal _))
  have m : E Φ ∈ LinearMap.range O.linearIsometry.toLinearMap := by
    rw [O.range_linearIsometry]
    refine Submodule.topologicalClosure_mono (iSup_mono fun i x hx => ?_) hΦ
    exact ⟨⟨x, Submodule.le_topologicalClosure _ hx⟩, rfl⟩
  obtain ⟨f, hf⟩ := m
  refine ⟨fun i => T' (f i), fun i => ?_, ?_⟩
  · refine ((cl i).preimage T'.continuous).closure_subset_iff.2 ?_ (f i).2
    rintro _ ⟨g, hg, rfl⟩
    exact Set.mem_preimage.2 ((hT' g).symm ▸ hW i g hg)
  · rw [← hT', ← hf]
    exact (O.hasSum_linearIsometry f).mapL T'

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Spec
