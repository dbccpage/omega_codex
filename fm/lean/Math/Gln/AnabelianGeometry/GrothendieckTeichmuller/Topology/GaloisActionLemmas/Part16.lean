import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

def LineCoordinate (S : Set ℂ) : C(Lf S, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

theorem lineCoordinate_mem (S : Set ℂ) : LineCoordinate S ∈ LineFunctionAlgebra S :=
  Algebra.subset_adjoin (Or.inl fun _ => rfl)

theorem aeval_coord_mem_lineFunctionAlgebra (S : Set ℂ) (h : ℂ[X]) : Polynomial.aeval (R := ℂ) (LineCoordinate S) h ∈ LineFunctionAlgebra S :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (lineCoordinate_mem S))
    (Polynomial.aeval_mem_adjoin_singleton ℂ _)

theorem aeval_coord_apply (S : Set ℂ) (h : ℂ[X]) (z : Lf S) :
    Polynomial.aeval (R := ℂ) (LineCoordinate S) h z = h.eval z.1 :=
  Polynomial.aeval_continuousMap_apply h (LineCoordinate S) z

theorem subset_image_of_puncturedLine_equiv (τ : ℂ ≃+* ℂ) {S S' : Set ℂ} (t : Lf S ≃ Lf S') (ht : ∀ z, (t z).1 = τ z.1) :
    S' ⊆ τ '' S := by
  intro s hs
  refine ⟨τ.symm s, ?_, τ.apply_symm_apply s⟩
  by_contra hn
  have h2 := (t ⟨τ.symm s, hn⟩).2
  rw [ht] at h2
  exact h2 (by simpa using hs)

theorem Cj_OL_of_finite (v1 : V1) (v4 : V4) (τ : ℂ ≃+* ℂ) {S S' : Set ℂ} (t : Lf S ≃ Lf S')
    (hS : S.Finite) (ht : ∀ z, (t z).1 = τ z.1) : ConjugateVarietyPair τ t (LineFunctionAlgebra S) (LineFunctionAlgebra S') :=
  ⟨v1 S hS, v1 S' ((hS.image τ).subset (subset_image_of_puncturedLine_equiv τ t ht)), (v4 τ).1 S S' t ht⟩

def LineConjEquiv (τ : ℂ ≃+* ℂ) (S : Set ℂ) : Lf S ≃ Lf (τ '' S) where
  toFun z := ⟨τ z.1, fun ⟨s, hs, he⟩ => z.2 ((τ.injective he) ▸ hs)⟩
  invFun z := ⟨τ.symm z.1, fun hs => z.2 ⟨_, hs, τ.apply_symm_apply _⟩⟩
  left_inv z := Subtype.ext (τ.symm_apply_apply _)
  right_inv z := Subtype.ext (τ.apply_symm_apply _)

theorem mor_lineFunctionAlgebra_of_polynomial (r0 : R0) (v1 : V1) (S T : Set ℂ) (hS : S.Finite) (h : ℂ[X])
    (l : C(Lf S, Lf T)) (hl : ∀ z, (l z).1 = h.eval z.1) : Mor (LineFunctionAlgebra S) (LineFunctionAlgebra T) l := by
  intro f hf
  let φ : C(Lf T, ℂ) →ₐ[ℂ] C(Lf S, ℂ) := ContinuousMap.compRightAlgHom ℂ ℂ l
  change φ f ∈ LineFunctionAlgebra S
  have hle : (LineFunctionAlgebra T).map φ ≤ LineFunctionAlgebra S := by
    rw [LineFunctionAlgebra, AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with hg | ⟨s, hs, hg⟩
    · have e : φ g = Polynomial.aeval (R := ℂ) (LineCoordinate S) h := by
        ext z
        rw [aeval_coord_apply]
        show g (l z) = _
        rw [hg, hl]
      rw [e]
      exact aeval_coord_mem_lineFunctionAlgebra S h
    · have hu : Polynomial.aeval (R := ℂ) (LineCoordinate S) (h - C s) * φ g = 1 := by
        ext z
        rw [ContinuousMap.mul_apply, aeval_coord_apply, ContinuousMap.one_apply, eval_sub, eval_C,
          mul_comm]
        have h3 := hg (l z)
        rw [hl] at h3
        exact h3
      exact (r0 (Lf S) (LineFunctionAlgebra S) (v1 S hS)).2 _ (aeval_coord_mem_lineFunctionAlgebra S _) _ hu
  exact hle ⟨f, hf, rfl⟩

theorem firstGaloisActionLemma_holds : lL1 := by
  intro r0 v1 v4 g2 g3 g4 τ
  refine ⟨?_, ?_, ?_⟩
  · intro S S' hS hS'
    subst hS'
    have ht : ∀ z, (LineConjEquiv τ S z).1 = τ z.1 := fun _ => rfl
    obtain ⟨E, hE⟩ := g2 _ _ τ (LineConjEquiv τ S) _ _ (Cj_OL_of_finite v1 v4 τ _ hS ht)
    exact ⟨LineConjEquiv τ S, E, hS, ht, hE⟩
  · intro S S' t E hE
    obtain ⟨hS, ht, hE'⟩ := hE
    have cj := Cj_OL_of_finite v1 v4 τ t hS ht
    exact ⟨cj, g4 _ _ τ t _ _ E cj hE'⟩
  · intro S S' T T' t u E F h l l' hE hF hl hl' g
    obtain ⟨hS, ht, hE'⟩ := hE
    obtain ⟨hT, hu, hF'⟩ := hF
    have cj1 := Cj_OL_of_finite v1 v4 τ t hS ht
    have cj2 := Cj_OL_of_finite v1 v4 τ u hT hu
    refine g3 _ _ _ _ τ t u _ _ _ _ E F l l' cj1 cj2 hE' hF' ?_ ?_ g
    · exact mor_lineFunctionAlgebra_of_polynomial r0 v1 S T hS h l hl
    · intro x
      apply Subtype.ext
      rw [hl', hu, ht, hl, Polynomial.eval_map]
      exact Polynomial.eval₂_at_apply (τ : ℂ →+* ℂ) _

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
