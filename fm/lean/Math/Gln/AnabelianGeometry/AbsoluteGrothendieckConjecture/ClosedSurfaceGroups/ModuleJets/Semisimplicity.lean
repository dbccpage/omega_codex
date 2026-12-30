import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.NilpotentPart

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open Module
variable {K F : Type} [Field K] [Group F] [CharZero K] [IsAlgClosed K]
variable {V N : Subgroup F} {h : ℕ} {x : Fin h → V → K} {w : Fin h → ℕ} {u : Fin h}
  {T : End K (F → K)} {E : ℕ → Submodule K (F → K)} {L : Fin h → End K (F → K)}
  (S : jetOperatorSystem V N x w u T E L)
include S

theorem eigen_of_mem_maxGenEigenspace_jets (j : ℕ) : ∀ f ∈ E j, ∀ μ, f ∈ T.maxGenEigenspace μ → T f - μ • f = 0 := by
  induction j with
  | zero => intro f hf μ _; rw [S.zero f hf]; simp
  | succ j ih =>
    have hE : ∀ {n : ℕ}, ∀ f ∈ E n, ∀ μ : K, T f - μ • f ∈ E n := fun f hf μ =>
      (E _).sub_mem (S.st _ f hf) ((E _).smul_mem _ hf)
    have hA : ∀ f ∈ E (j + 1), ∀ μ, f ∈ T.maxGenEigenspace μ →
        (∀ (v : V) (y : F), (T f - μ • f) (v * y) = (T f - μ • f) v + (T f - μ • f) y) ∧
        ∃ a : Fin h → K, (∀ v : V, (T f - μ • f) v = ∑ i, a i * x i v) ∧ a u = 0 := by
      intro f hf μ hg
      have h1 := additive_of_directions_eq_zero S (hE f hf μ) fun i => by
        rw [direction_sub_smul_comm S hf]; exact ih _ (S.low j f hf i) _ (L_gen S hf hg i)
      refine ⟨h1, ?_⟩
      by_cases h0 : μ = 0
      · subst h0
        exact ⟨0, fun v => by rw [moduleJet_B0 S hf hg]; simp, rfl⟩
      · obtain ⟨a, ha, hw⟩ := S.hom _ _ (hE f hf μ) μ (sub_smul_mem_maxGenEigenspace T μ f hg) h1 (S.cyc _ f hf μ hg).2
        exact ⟨a, ha, hw u (by rw [S.wu, Nat.cast_zero]; exact Ne.symm h0)⟩
    have hK : ∀ f ∈ E (j + 2), ∀ μ, f ∈ T.maxGenEigenspace μ → L u f ∈ ⨆ ν, T.eigenspace ν := by
      intro f hf μ hg
      have hL := fun i => hA _ (S.low _ f hf i) _ (L_gen S hf hg i)
      simp only [← direction_sub_smul_comm S hf] at hL
      choose hL1 a ha hau using hL
      set g := T f - μ • f with hgd
      have h1 : ∀ y v : V, g (v * y) - g v = g y + ∑ i, L i g y * x i v := fun y =>
        S.tay _ g (hE f hf μ) y _ fun i v => by rw [hL1]; ring
      have h2 : ∀ y : V, L u g y = 0 := fun y => by
        have h3 : ∑ k, (L k g y - ∑ i, x i y * a i k) • x k = 0 := by
          funext v
          have e1 := h1 y v
          have e2 := h1 v y
          have e3 : g (v * y) = g (y * v) := (S.cyc _ f hf μ hg).1 v y
          have e4 : ∑ i, L i g v * x i y = ∑ k, (∑ i, x i y * a i k) * x k v := by
            simp only [ha, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
          rw [← e4]
          linear_combination e2 - e1 + e3
        have := Fintype.linearIndependent_iff.1 S.ind _ h3 u
        simpa [hau] using this
      have h4 : T (L u g) = 0 := S.cst _ _ (S.low _ g (hE f hf μ) u) fun v y => by rw [hL1, h2, zero_add]
      have h5 : T (L u f) - (μ - w u) • L u f = 0 := by
        by_cases h0 : μ - w u = 0
        · have := L_gen S hf hg u
          rw [h0] at this ⊢
          exact moduleJet_B0 S (S.low _ f hf u) this
        · rw [← direction_sub_smul_comm S hf]
          exact eq_zero_of_mem_maxGenEigenspace_of_ne₂ T _ (L_gen S (hE f hf μ) (sub_smul_mem_maxGenEigenspace T μ f hg) u) (c := 0)
            (by rw [h4, zero_smul]) (Ne.symm h0)
      exact Submodule.mem_iSup_of_mem _ (End.mem_eigenspace_iff.2 (sub_eq_zero.1 h5))
    intro f hf μ hg
    obtain ⟨f', hf', rfl⟩ := S.onto _ f hf
    have := S.fin (j + 2)
    exact sub_eq_zero.2 (eigenvector_of_genEigenvector_mem_iSup_eigenspace T μ _ hg
      (le_of_maxGenEigenspace_mem T (E (j + 2)) (S.st _) ((⨆ ν, T.eigenspace ν).comap (L u)) (fun ν g h1 h2 => hK g h1 ν h2) hf'))

theorem jets_le_span_integer_eigenvectors (j : ℕ) : E j ≤ Submodule.span K {g | g ∈ E j ∧ ∃ k : ℕ, k ≤ j ∧ T g = (k : K) • g} := by
  have := S.fin j
  refine le_of_maxGenEigenspace_mem T (E j) (S.st j) _ fun μ f hf hg => ?_
  by_cases hk : ∃ k : ℕ, k ≤ j ∧ μ = k
  · obtain ⟨k, kj, rfl⟩ := hk
    exact Submodule.subset_span ⟨hf, k, kj, sub_eq_zero.1 (eigen_of_mem_maxGenEigenspace_jets S j f hf _ hg)⟩
  · rw [moduleJet_W S j f hf μ hg fun k kj e => hk ⟨k, kj, e⟩]
    exact Submodule.zero_mem _

theorem core_wt (j : ℕ) (f : F → K) (hf : f ∈ E j) (k : ℤ) (hk : T f = (k : K) • f) (h0 : f ≠ 0) :
    0 ≤ k ∧ k ≤ j := by
  by_contra hn
  refine h0 (moduleJet_W S j f hf k (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 hk)) fun m mj e => hn ?_)
  have : k = m := by exact_mod_cast e
  omega

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
