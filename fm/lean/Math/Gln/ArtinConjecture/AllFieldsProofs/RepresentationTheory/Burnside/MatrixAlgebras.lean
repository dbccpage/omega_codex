import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.Burnside.Statement
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.SimpleModule.Basic

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.BurnsideMatrixAlgebra

theorem burnside_end {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (A : Subalgebra K (Module.End K V))
    (h : ∀ W : Submodule K V, (∀ a ∈ A, ∀ x ∈ W, a x ∈ W) → W = ⊥ ∨ W = ⊤) : A = ⊤ := by
  have hsimple : IsSimpleModule A V := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    rcases h (W.restrictScalars K) (fun a ha x hx => W.smul_mem ⟨a, ha⟩ hx) with h0 | h0
    · exact Or.inl (by simpa using h0)
    · exact Or.inr (by simpa using h0)
  rw [eq_top_iff]
  intro f _
  have hs := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := A) (V := V) K).2
  let F : Module.End (Module.End A V) V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g x => by
        obtain ⟨c, rfl⟩ := hs g
        show f (c • x) = c • f x
        exact f.map_smul c x }
  classical
  let b := Module.finBasis K V
  obtain ⟨r, hr⟩ := jacobson_density (R := A) F (Finset.univ.image b)
  have : f = (r : Module.End K V) :=
    b.ext fun i => hr (b i) (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
  exact this ▸ r.2

theorem burnside_mat {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) K))
    (h : ∀ V : Submodule K (Fin n → K), (∀ A ∈ S, ∀ x ∈ V, A.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) :
    Algebra.adjoin K S = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let e := (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K))
    have hT : (Algebra.adjoin K S).map e.toAlgHom = ⊤ := by
      refine burnside_end _ (fun W hW => h W (fun A hA x hx => ?_))
      have := hW (e A) ⟨A, Algebra.subset_adjoin hA, rfl⟩ x hx
      simpa [e, Matrix.toLinAlgEquiv'_apply] using this
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hxy⟩ : e x ∈ (Algebra.adjoin K S).map e.toAlgHom := by
      rw [hT]; exact Algebra.mem_top
    exact e.injective hxy ▸ hy

end ArtinAllFieldsLemmas.BurnsideMatrixAlgebra

theorem ArtinAllFieldsProofs.Top.BurnsideMat.head_holds : ArtinAllFieldsProofs.Top.BurnsideMat.Head := by
  unfold ArtinAllFieldsProofs.Top.BurnsideMat.Head
  exact fun K _ _ n S h => ArtinAllFieldsLemmas.BurnsideMatrixAlgebra.burnside_mat S h
