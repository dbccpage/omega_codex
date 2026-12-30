import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open Module Filter Topology

theorem exists_ringHom_end {k K n V W : Type} [Field k] [Field K] [Algebra k K] [Fintype n]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W] [Module k W] [IsScalarTower k K W]
    (b : Basis n k V) (β : Basis n K W) (u : V →ₗ[k] W) (h : ∀ i, β i = u (b i)) :
    ∃ L : End k V →+* End K W, (∀ M v, L M (u v) = u (M v)) ∧
      (∀ (c : k) M, L (c • M) = algebraMap k K c • L M) ∧
      ∀ M, LinearMap.trace K W (L M) = algebraMap k K (LinearMap.trace k V M) := by
  classical
  let L : End k V →+* End K W := (Matrix.toLinAlgEquiv β).toRingHom.comp
    ((algebraMap k K).mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toRingHom)
  have hL (M) : L M = Matrix.toLin β β ((LinearMap.toMatrix b b M).map (algebraMap k K)) := rfl
  have hu (M v) : L M (u v) = u (M v) := by
    suffices (L M).restrictScalars k ∘ₗ u = u ∘ₗ M from LinearMap.congr_fun this v
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← h, hL, Matrix.toLin_self,
      LinearMap.comp_apply, ← b.sum_repr (M (b i)), map_sum]
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply, algebraMap_smul, map_smul, h]
  refine ⟨L, hu, fun c M => β.ext fun i => by simp [h, hu], fun M => ?_⟩
  rw [LinearMap.trace_eq_matrix_trace K β, hL, LinearMap.toMatrix_toLin,
    LinearMap.trace_eq_matrix_trace k b, AddMonoidHom.map_trace]

theorem smooth_of_fixes_generators {K k L Γ : Type} [Field K] [Field k] [Algebra K k]
    [Algebra.IsAlgebraic K k] [Field L] [Algebra k L] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {π : Γ →* k ≃ₐ[K] k} (hπ : Continuous π) {J : Set L}
    (hJ : IntermediateField.adjoin k J = ⊤) {s : Γ → RingAut L}
    (hs : ∀ γ c, s γ (algebraMap k L c) = algebraMap k L (π γ c)) (fix : ∀ γ, ∀ z ∈ J, s γ z = z)
    (z : L) : IsOpen {γ | s γ z = z} ∧ ∀ γ γ', s (γ' * γ) z = s γ' (s γ z) := by
  have key (z : L) : (∀ᶠ γ in 𝓝 1, s γ z = z) ∧ ∀ γ γ', s (γ' * γ) z = s γ' (s γ z) := by
    have hz : z ∈ IntermediateField.adjoin k J := hJ.ge trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz => simp [fix _ z hz]
    | algebraMap c =>
      refine ⟨?_, by simp [hs]⟩
      have : IsOpen {γ | π γ c = c} := (stabilizer_isOpen_of_isIntegral (K := K) c).preimage hπ
      filter_upwards [this.mem_nhds (x := 1) (by simp)] with γ h using by rw [hs, h]
    | add x y _ _ hx hy =>
      exact ⟨(hx.1.and hy.1).mono fun γ h => by simp [h], by simp [hx.2, hy.2]⟩
    | inv x _ hx => exact ⟨hx.1.mono fun γ h => by simp [h], by simp [hx.2]⟩
    | mul x y _ _ hx hy =>
      exact ⟨(hx.1.and hy.1).mono fun γ h => by simp [h], by simp [hx.2, hy.2]⟩
  let S : Γ →* RingAut L := .mk' s fun γ' γ => RingEquiv.ext fun z => (key z).2 γ γ'
  exact ⟨((MulAction.stabilizer (RingAut L) z).comap S).isOpen_of_mem_nhds (key z).1, (key z).2⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
