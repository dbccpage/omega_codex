import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Module Module.End
variable {K M M' : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] {T : End K M} {S S' : Submodule K M} {A A' A'' : Set K}
def weightPartOfSubmodule (T : End K M) (S : Submodule K M) (A : Set K) : Submodule K M := ⨆ z : A, S ⊓ T.maxGenEigenspace z
theorem weightPartOfSubmodule_le : weightPartOfSubmodule T S A ≤ S := iSup_le fun _ => inf_le_left
theorem weightPartOfSubmodule_mono (h : S ≤ S') : weightPartOfSubmodule T S A ≤ weightPartOfSubmodule T S' A := iSup_mono fun _ => inf_le_inf_right _ h
theorem mem_weightPartOfSubmodule_of_genEigenspace {f z} (a : f ∈ S) (b : f ∈ T.maxGenEigenspace z) (c : z ∈ A) : f ∈ weightPartOfSubmodule T S A := Submodule.mem_iSup_of_mem ⟨z, c⟩ ⟨a, b⟩
theorem eq_zero_of_mem_weightPart_compl {f} (a : f ∈ weightPartOfSubmodule T S A) (b : f ∈ weightPartOfSubmodule T S' Aᶜ) : f = 0 := by
  have k (S : Submodule K M) (A : Set K) : weightPartOfSubmodule T S A ≤ ⨆ z ∈ A, T.maxGenEigenspace z := iSup_le fun z => inf_le_right.trans (le_biSup T.maxGenEigenspace z.2)
  exact Submodule.disjoint_def.1 (T.independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right) f (k _ _ a) (k _ _ b)
theorem bilinear_mem_weightPartOfSubmodule {D : End K M'} (B : M →ₗ[K] M →ₗ[K] M') (s : ∀ f ∈ S, T f ∈ S) (h : ∀ u ∈ S, ∀ v ∈ S, D (B u v) = B (T u) v + B u (T v)) (w : ∀ a ∈ A, ∀ b ∈ A', a + b ∈ A'')
    {u v} (a : u ∈ weightPartOfSubmodule T S A) (b : v ∈ weightPartOfSubmodule T S A') : B u v ∈ weightPartOfSubmodule D ⊤ A'' := by
  have s' (z : K) (f) (m : f ∈ S) : (T - z • 1 : End K M) f ∈ S := S.sub_mem (s f m) (S.smul_mem z m)
  have k (a b : K) (m : ℕ) : ∀ u ∈ S, ((T - a • 1) ^ m) u = 0 → ∀ n : ℕ, ∀ v ∈ S, ((T - b • 1) ^ n) v = 0 → B u v ∈ D.maxGenEigenspace (a + b) := by
    induction m with
    | zero => intro u _ e n v _ _; simp [show u = 0 from e]
    | succ m i =>
      intro u x e n
      induction n with
      | zero => intro v _ e; simp [show v = 0 from e]
      | succ n j =>
        intro v y e'
        obtain ⟨k, o⟩ := (mem_maxGenEigenspace _ _ _).1 (add_mem (i _ (s' a u x) e _ v y e') (j _ (s' b v y) e'))
        refine (mem_maxGenEigenspace _ _ _).2 ⟨k + 1, ?_⟩
        rw [pow_succ, End.mul_apply, ← o]
        simp [h u x v y, add_smul]
        abel
  refine (show Submodule.map₂ B _ _ ≤ _ from ?_) (Submodule.apply_mem_map₂ B a b)
  simp only [weightPartOfSubmodule, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
  refine iSup_le fun a => iSup_le fun b => Submodule.map₂_le.2 fun u x v y => ?_
  obtain ⟨m, e⟩ := (mem_maxGenEigenspace _ _ _).1 x.2
  obtain ⟨n, e'⟩ := (mem_maxGenEigenspace _ _ _).1 y.2
  exact mem_weightPartOfSubmodule_of_genEigenspace trivial (k _ _ m u x.1 e n v y.1 e') (w _ (Subtype.property _) _ (Subtype.property _))
theorem le_weightPartOfSubmodule_of_eigenvalues [IsAlgClosed K] [FiniteDimensional K S] (s : ∀ f ∈ S, T f ∈ S) (h : ∀ f ∈ S, f ≠ 0 → ∀ z, T f = z • f → z ∈ A) : S ≤ weightPartOfSubmodule T S A := by
  have := congrArg (Submodule.map S.subtype) (iSup_maxGenEigenspace_eq_top (T.restrict s))
  rw [Submodule.map_iSup, Submodule.map_subtype_top] at this
  refine this.ge.trans (iSup_le fun z => (S.inf_genEigenspace T s).ge.trans fun f m => ?_)
  by_cases c : z ∈ A
  · exact mem_weightPartOfSubmodule_of_genEigenspace m.1 m.2 c
  obtain ⟨k, e⟩ := (mem_maxGenEigenspace _ _ _).1 m.2
  have x := m.1
  clear m
  suffices f = 0 from this ▸ zero_mem _
  induction k generalizing f with
  | zero => exact e
  | succ k i => exact by_contra fun n => c (h f x n z (sub_eq_zero.1 (i _ e (S.sub_mem (s f x) (S.smul_mem z x)))))
open Classical in
theorem projection_mem_weightPart_and_compl [IsAlgClosed K] [FiniteDimensional K S] (s : ∀ f ∈ S, T f ∈ S) {P : End K M} (h : ∀ f ∈ S, ∀ z, f ∈ T.maxGenEigenspace z → P f = if z ∈ A then f else 0) {f} (m : f ∈ S) :
    P f ∈ weightPartOfSubmodule T S A ∧ f - P f ∈ weightPartOfSubmodule T S Aᶜ := by
  refine Submodule.iSup_induction _ (motive := fun f => P f ∈ weightPartOfSubmodule T S A ∧ f - P f ∈ weightPartOfSubmodule T S Aᶜ) (le_weightPartOfSubmodule_of_eigenvalues (A := Set.univ) s (fun _ _ _ _ _ => trivial) m) (fun z f m => ?_) (by simp) fun x y a b => ?_
  · rw [h f m.1 z m.2]
    split_ifs with c
    exacts [⟨mem_weightPartOfSubmodule_of_genEigenspace m.1 m.2 c, by simp⟩, ⟨zero_mem _, by simpa using mem_weightPartOfSubmodule_of_genEigenspace m.1 m.2 c⟩]
  · rw [map_add, add_sub_add_comm]
    exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
