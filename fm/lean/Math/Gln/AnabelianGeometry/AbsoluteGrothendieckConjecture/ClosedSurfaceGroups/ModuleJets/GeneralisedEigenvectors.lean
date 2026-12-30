import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open Module
variable {K M M' : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

theorem map_mem_maxGenEigenspace_sub (T : End K M) (T' : End K M') (S : Submodule K M) (hS : ∀ f ∈ S, T f ∈ S)
    (D : M →ₗ[K] M') (c : K) (hD : ∀ f ∈ S, D (T f) = T' (D f) + c • D f) (μ : K) (f : M) (hf : f ∈ S)
    (hg : f ∈ T.maxGenEigenspace μ) : D f ∈ T'.maxGenEigenspace (μ - c) := by
  rw [End.mem_maxGenEigenspace] at hg ⊢
  obtain ⟨k, hk⟩ := hg
  refine ⟨k, ?_⟩
  induction k generalizing f with
  | zero => simp only [pow_zero, End.one_apply] at hk ⊢; rw [hk, map_zero]
  | succ k ih =>
    rw [pow_succ, End.mul_apply] at hk ⊢
    have e : (T' - (μ - c) • (1 : End K M')) (D f) = D ((T - μ • (1 : End K M)) f) := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, hD f hf, sub_smul]
      abel
    rw [e]
    exact ih _ (S.sub_mem (hS f hf) (S.smul_mem μ hf)) hk

theorem sub_smul_mem_maxGenEigenspace (T : End K M) (μ : K) (f : M) (hg : f ∈ T.maxGenEigenspace μ) :
    T f - μ • f ∈ T.maxGenEigenspace μ := by
  have h := map_mem_maxGenEigenspace_sub T T ⊤ (fun _ _ => trivial) T 0 (fun _ _ => by simp) μ f trivial hg
  rw [sub_zero] at h
  exact Submodule.sub_mem _ h (Submodule.smul_mem _ _ hg)

theorem eq_zero_of_mem_maxGenEigenspace_of_ne₂ (T : End K M) {μ c : K} (f : M) (hg : f ∈ T.maxGenEigenspace μ) (hc : T f = c • f)
    (hne : c ≠ μ) : f = 0 :=
  Submodule.disjoint_def.1 ((End.independent_maxGenEigenspace T).pairwiseDisjoint hne) f
    (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 hc)) hg

theorem eigenvector_of_genEigenvector_mem_iSup_eigenspace (T : End K M) (μ : K) (f : M) (hg : f ∈ T.maxGenEigenspace μ)
    (hf : f ∈ ⨆ ν, T.eigenspace ν) : T f = μ • f := by
  have h1 : (⨆ ν, T.eigenspace ν) ≤ T.eigenspace μ ⊔ ⨆ (ν) (_ : ν ≠ μ), T.maxGenEigenspace ν := by
    refine iSup_le fun ν => ?_
    by_cases h : ν = μ
    · rw [h]; exact le_sup_left
    · exact le_sup_of_le_right (End.eigenspace_le_maxGenEigenspace.trans (le_iSup₂_of_le ν h le_rfl))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h1 hf)
  have hb' : b ∈ T.maxGenEigenspace μ := by
    have := Submodule.sub_mem _ hg (End.eigenspace_le_maxGenEigenspace ha)
    rwa [add_sub_cancel_left] at this
  have h0 : b = 0 := Submodule.disjoint_def.1 (End.independent_maxGenEigenspace T μ) b hb' hb
  rw [h0, add_zero]
  exact End.mem_eigenspace_iff.1 ha

theorem le_of_maxGenEigenspace_mem [IsAlgClosed K] (T : End K M) (S : Submodule K M) [FiniteDimensional K S]
    (hS : ∀ f ∈ S, T f ∈ S) (P : Submodule K M)
    (hP : ∀ μ, ∀ f ∈ S, f ∈ T.maxGenEigenspace μ → f ∈ P) : S ≤ P := by
  intro f hf
  have h1 : (⟨f, hf⟩ : S) ∈ ⨆ μ, End.maxGenEigenspace (T.restrict hS) μ := by
    rw [End.iSup_maxGenEigenspace_eq_top]; trivial
  have h2 : (⨆ μ, End.maxGenEigenspace (T.restrict hS) μ) ≤ P.comap S.subtype := iSup_le fun μ g hg => by
    have := map_mem_maxGenEigenspace_sub (T.restrict hS) T ⊤ (fun _ _ => trivial) S.subtype 0 (fun _ _ => by simp) μ g trivial hg
    rw [sub_zero] at this
    exact hP μ g g.2 this
  exact h2 h1

theorem coeff_eq_zero_of_mem_maxGenEigenspace {h : ℕ} (T : End K M) (x : Fin h → M) (hx : LinearIndependent K x) (w : Fin h → K)
    (hw : ∀ i, T (x i) = w i • x i) (a : Fin h → K) (μ : K) (hg : ∑ i, a i • x i ∈ T.maxGenEigenspace μ)
    (k : Fin h) (hk : w k ≠ μ) : a k = 0 := by
  have h1 := eigenvector_of_genEigenvector_mem_iSup_eigenspace T μ _ hg (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (w i) (End.mem_eigenspace_iff.2 (hw i))))
  have h2 : ∑ i, (a i * (w i - μ)) • x i = 0 := by
    simp only [map_sum, map_smul, hw, Finset.smul_sum, smul_smul] at h1
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, h1, mul_comm (a _) μ, sub_self]
  exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hx _ h2 k)).resolve_right (sub_ne_zero.2 hk)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
