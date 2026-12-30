import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace

theorem exists_bounded_point_dual_basis_aux {K S : Type} [NormedField K] [IsUltrametricDist K] [TopologicalSpace S] [CompactSpace S]
    (n : ℕ) : ∀ W : Submodule K (S → K), FiniteDimensional K W → Module.finrank K W = n →
      (∀ f ∈ W, Continuous f) → ∃ (d : ℕ) (φ : Fin d → S → K) (x : Fin d → S),
        Submodule.span K (Set.range φ) = W ∧ (∀ i j, φ i (x j) = if i = j then 1 else 0) ∧ ∀ i q, ‖φ i q‖ ≤ 1 := by
  refine Nat.strong_induction_on n ?_
  intro n ih W hfd hd hW
  classical
  by_cases hb : W = ⊥
  · subst hb
    exact ⟨0, Fin.elim0, Fin.elim0, by simp, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hfc := hW f hfW
  have hS : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hf0 (funext fun q => isEmptyElim q)
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hfc.norm.continuousOn
  have hmax : ∀ q, ‖f q‖ ≤ ‖f x0‖ := fun q => (isMaxOn_iff.mp hx0) q (Set.mem_univ q)
  have hfx0 : f x0 ≠ 0 := by
    intro h
    apply hf0
    funext q
    have := hmax q
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.mp this
  let f0 : S → K := (f x0)⁻¹ • f
  have hf0W : f0 ∈ W := W.smul_mem _ hfW
  have hf0x0 : f0 x0 = 1 := by simp [f0, hfx0]
  have hf0n : ∀ q, ‖f0 q‖ ≤ 1 := by
    intro q
    simp only [f0, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hfx0), mul_one]
    exact hmax q
  let W' : Submodule K (S → K) := W ⊓ LinearMap.ker (LinearMap.proj x0 : (S → K) →ₗ[K] K)
  have hW'm : ∀ g, g ∈ W' ↔ g ∈ W ∧ g x0 = 0 := fun g => by
    simp [W', Submodule.mem_inf, LinearMap.mem_ker]
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have h2 : f0 ∈ W' := h ▸ hf0W
    rw [hW'm, hf0x0] at h2
    exact one_ne_zero h2.2
  have hfd' : FiniteDimensional K W' := Submodule.finiteDimensional_of_le inf_le_left
  have hrk : Module.finrank K W' < n := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨m, φ, x, hsp, hdu, hbd⟩ := ih _ hrk W' hfd' rfl (fun g hg => hW g ((hW'm g).mp hg).1)
  have hφW' : ∀ i, φ i ∈ W' := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hφx0 : ∀ i, φ i x0 = 0 := fun i => ((hW'm _).mp (hφW' i)).2
  let g0 : S → K := f0 - ∑ k, f0 (x k) • φ k
  have hg0 : ∀ q, g0 q = f0 q - ∑ k, f0 (x k) * φ k q := fun q => by
    simp [g0, Finset.sum_apply]
  have hg0x0 : g0 x0 = 1 := by rw [hg0]; simp [hφx0, hf0x0]
  have hg0W : g0 ∈ W := W.sub_mem hf0W (W.sum_mem fun k _ => W.smul_mem _ ((hW'm _).mp (hφW' k)).1)
  refine ⟨m + 1, Fin.cons g0 φ, Fin.cons x0 x, ?_, ?_, ?_⟩
  · rw [Fin.range_cons, Submodule.span_insert, hsp]
    apply le_antisymm
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hg0W) inf_le_left
    · intro g hg
      have hr : g - g x0 • g0 ∈ W' := by
        rw [hW'm]
        refine ⟨W.sub_mem hg (W.smul_mem _ hg0W), ?_⟩
        simp [hg0x0]
      exact Submodule.mem_sup.mpr ⟨g x0 • g0, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g0),
        _, hr, by abel⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero, if_true]
      exact hg0x0
    · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j).symm, hg0]
      simp [hdu]
    · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero i)]
      exact hφx0 i
    · rw [Fin.cons_succ, Fin.cons_succ, hdu]
      simp
  · intro i q
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, hg0, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf0n q) ?_)
      rw [norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (hf0n _) (norm_nonneg _) (hbd k q)
    · rw [Fin.cons_succ]
      exact hbd i q

theorem exists_basis_dual_to_points_norm_le_one {K S : Type} [NormedField K] [IsUltrametricDist K] [TopologicalSpace S] [CompactSpace S]
    (W : Submodule K (S → K)) [FiniteDimensional K W] (hW : ∀ f ∈ W, Continuous f) :
    ∃ (d : ℕ) (φ : Fin d → S → K) (x : Fin d → S), Submodule.span K (Set.range φ) = W ∧
      (∀ i j, φ i (x j) = if i = j then 1 else 0) ∧ ∀ i q, ‖φ i q‖ ≤ 1 :=
  exists_bounded_point_dual_basis_aux _ W inferInstance rfl hW

theorem eq_sum_mul_of_dual_to_points {K S : Type} [Field K] {d : ℕ} (φ : Fin d → S → K) (x : Fin d → S)
    (hdu : ∀ i j, φ i (x j) = if i = j then 1 else 0) {g : S → K}
    (hg : g ∈ Submodule.span K (Set.range φ)) : ∀ q, g q = ∑ k, g (x k) * φ k q := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hg
  intro q
  simp [Finset.sum_apply, hdu]

theorem basisDualToPoints_holds : BasisDualToPoints := by
  intro p _ X W hfd hW
  obtain ⟨d, φ, x, hsp, hdu, hbd⟩ := exists_basis_dual_to_points_norm_le_one W (fun f hf => (hW f hf).1)
  have hφW : ∀ i, φ i ∈ W := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hexp : ∀ g ∈ W, ∀ q, g q = ∑ k, g (x k) * φ k q := fun g hg => eq_sum_mul_of_dual_to_points φ x hdu (hsp.symm ▸ hg)
  have hcomp : ∀ i e, (φ i ∘ X.κ e) ∈ W := fun i e => (hW _ (hφW i)).2 e
  have hcont : ∀ i, Continuous (φ i) := fun i => (hW _ (hφW i)).1
  let ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p] :=
    { toFun := fun e => Matrix.of fun k i => φ i (X.κ e⁻¹ (x k))
      map_one' := by
        ext k i
        simp only [inv_one, map_one, MulAut.one_apply, Matrix.of_apply, hdu, Matrix.one_apply]
        exact if_congr eq_comm rfl rfl
      map_mul' := fun e e' => by
        ext k i
        simp only [Matrix.of_apply, Matrix.mul_apply, _root_.mul_inv_rev, map_mul, MulAut.mul_apply]
        have h1 := hexp _ (hcomp i e'⁻¹) (X.κ e⁻¹ (x k))
        simp only [Function.comp] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _ }
  have hρc : Continuous ρ := by
    refine continuous_matrix fun k i => ?_
    exact (hcont i).comp (X.con.2.2.comp (continuous_inv.prodMk continuous_const))
  refine ⟨d, ρ, φ, x, ⟨hρc, fun i => ⟨hcont i, fun e q => ?_⟩⟩, hsp, hdu, hbd⟩
  have h1 := hexp _ (hcomp i e⁻¹) q
  simp only [Function.comp] at h1
  exact h1

end ProPGrothendieck.SurfaceGroupOuterActions.C
