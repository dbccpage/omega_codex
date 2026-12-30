import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypes.TestTorusElement
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.KTypeCochainVanishing
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.PositiveRootIndex
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem eq_sum_smul_pv_of_cj_eq_neg (P : ComplexLieAlgebraCoordinates D) (hP : ∀ ι, P (cj D ι) = - P ι) :
    P = ∑ p : WeightBasisIndex₂ D j, P p.1.1 p.2.1 p.2.2 • pv D j p := by
  funext ι
  ext a b
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hι : Phi D j ι
  · rw [Finset.sum_eq_single ((⟨ι, hι⟩, a, b) : WeightBasisIndex₂ D j)]
    · simp [pv]
    · intro p _ hp
      unfold pv
      split_ifs with h1 h2
      · rw [Matrix.single_apply]
        split_ifs with h3
        · exfalso; apply hp
          obtain ⟨h4, h5⟩ := h3
          exact Prod.ext (Subtype.ext h1.symm) (Prod.ext h4 h5)
        · simp
      · exact absurd (h2 ▸ hι) (not_phi_conjEmbedding_of_phi D j p.1.2)
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hc : Phi D j (cj D ι) := (phi_or D j ι).resolve_left hι
    rw [Finset.sum_eq_single ((⟨cj D ι, hc⟩, a, b) : WeightBasisIndex₂ D j)]
    · have hne : ι ≠ cj D ι := fun e => cj_ne_self D j ι e.symm
      simp [pv, hne, conjEmbedding_conjEmbedding₄, hP]
    · intro p _ hp
      unfold pv
      split_ifs with h1 h2
      · exact absurd (h1 ▸ p.1.2) hι
      · rw [Matrix.neg_apply, Matrix.single_apply]
        split_ifs with h3
        · exfalso; apply hp
          obtain ⟨h4, h5⟩ := h3
          have h6 : p.1.1 = cj D ι := by rw [h2, conjEmbedding_conjEmbedding₄]
          exact Prod.ext (Subtype.ext h6) (Prod.ext h4 h5)
        · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h

theorem span_all (X : ComplexLieAlgebraCoordinates D) :
    X ∈ Submodule.span ℂ ({Y : ComplexLieAlgebraCoordinates D | ∀ ι, Y (cj D ι) = Y ι} ∪ Set.range (pv D j)) := by
  have hX : X = (fun ι => (1 / 2 : ℂ) • (X ι + X (cj D ι))) + (fun ι => (1 / 2 : ℂ) • (X ι - X (cj D ι))) := by
    funext ι; simp only [Pi.add_apply]; module
  rw [hX]
  apply Submodule.add_mem
  · apply Submodule.subset_span
    left
    intro ι
    show (1 / 2 : ℂ) • (X (cj D ι) + X (cj D (cj D ι))) = (1 / 2 : ℂ) • (X ι + X (cj D ι))
    rw [conjEmbedding_conjEmbedding₄, add_comm]
  · rw [eq_sum_smul_pv_of_cj_eq_neg D j (fun ι => (1 / 2 : ℂ) • (X ι - X (cj D ι)))
      (by intro ι; simp only [conjEmbedding_conjEmbedding₄]; rw [← smul_neg, neg_sub])]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    right
    exact ⟨p, rfl⟩

theorem alt_zero {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[ℂ] N) (S : Set M) (hS : ∀ x, x ∈ Submodule.span ℂ S)
    (h : ∀ X : Fin n → M, (∀ m, X m ∈ S) → f X = 0) : f = 0 := by
  have key : ∀ r : ℕ, ∀ X : Fin n → M, (∀ m : Fin n, r ≤ (m : ℕ) → X m ∈ S) → f X = 0 := by
    intro r
    induction r with
    | zero => intro X hX; exact h X (fun m => hX m (Nat.zero_le _))
    | succ r ih =>
      intro X hX
      by_cases hr : r < n
      · set m0 : Fin n := ⟨r, hr⟩
        suffices H : ∀ v ∈ Submodule.span ℂ S, f (Function.update X m0 v) = 0 by
          have := H (X m0) (hS _)
          rwa [Function.update_eq_self] at this
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          apply ih
          intro m hm
          by_cases hm0 : m = m0
          · rw [hm0, Function.update_self]; exact hv
          · rw [Function.update_of_ne hm0]
            apply hX
            have : (m : ℕ) ≠ r := fun e => hm0 (Fin.ext e)
            omega
        | zero => exact f.map_update_zero X m0
        | add u w _ _ hu hw => rw [f.map_update_add, hu, hw, add_zero]
        | smul c u _ hu => rw [f.map_update_smul, hu, smul_zero]
      · apply ih
        intro m hm
        exact absurd m.2 (by omega)
  ext X
  exact key n X (fun m hm => absurd m.2 (by omega))

end ArtinGaloisProofs.KTypeCochainVanishing
