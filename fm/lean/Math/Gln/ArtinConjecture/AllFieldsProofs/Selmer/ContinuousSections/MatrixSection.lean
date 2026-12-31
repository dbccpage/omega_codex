import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.AdicSection
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.DeterminantLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
open IsLocalRing ArtinSoluble ArtinAllFields.Gal

theorem map_max {P U : Type} [CommRing P] [CommRing U] [IsLocalRing P] [IsLocalRing U]
    (π : P →+* U) (hπ : Function.Surjective π) : (maximalIdeal P).map π = maximalIdeal U := by
  haveI := Function.Surjective.isLocalHom π hπ
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]; intro y hy; exact map_nonunit π y hy
  · intro d hd
    obtain ⟨y, rfl⟩ := hπ d
    apply Ideal.mem_map_of_mem
    rw [mem_maximalIdeal, mem_nonunits_iff] at hd ⊢
    exact fun hu => hd (hu.map π)

theorem exists_mat_section {P U : Type} [CommRing P] [CommRing U] [IsLocalRing P] [IsLocalRing U]
    [IsAdicComplete (maximalIdeal P) P] [IsHausdorff (maximalIdeal U) U] (π : P →+* U) (hπ : Function.Surjective π)
    (n : ℕ) :
    ∃ Λ : Mat n U → Mat n P, (∀ A, (Λ A).map π = A) ∧ Λ 1 = 1 ∧
      ∀ k (A B : Mat n U), (∀ i j, A i j - B i j ∈ maximalIdeal U ^ k) →
        ∀ i j, Λ A i j - Λ B i j ∈ maximalIdeal P ^ k := by
  have hm := map_max π hπ
  obtain ⟨s, hs, hsc⟩ := exists_adic_section π (maximalIdeal P) (maximalIdeal U)
    (fun k d hd => by
      rw [← hm, ← Ideal.map_pow] at hd
      exact (Ideal.mem_map_iff_of_surjective π hπ).1 hd)
    (fun k y hy => by rw [← hm, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem π hy)
  refine ⟨fun A => Matrix.of fun i j => s (A i j) - s ((1 : Mat n U) i j) + (1 : Mat n P) i j, fun A => ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_sub, hs]
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · ext i j; simp
  · intro k A B h i j
    simp only [Matrix.of_apply]
    have := hsc k _ _ (h i j)
    convert this using 1; ring

theorem isCont_of_section {T P U : Type} [TopologicalSpace T] [CommRing P] [CommRing U] [IsLocalRing P]
    [IsLocalRing U] {n : ℕ} (Λ : Mat n U → Mat n P)
    (hΛ : ∀ k (A B : Mat n U), (∀ i j, A i j - B i j ∈ maximalIdeal U ^ k) →
      ∀ i j, Λ A i j - Λ B i j ∈ maximalIdeal P ^ k)
    {X : T → Mat n U} (hX : IsCont U X) : IsCont P fun t => Λ (X t) := by
  apply IsCont.pi; intro i
  apply IsCont.pi; intro j
  rw [isCont_self_iff]
  intro k t
  have hij : ∀ i j, IsCont U fun t => X t i j := fun i j => (hX.apply i).apply j
  have ev : ∀ᶠ t' in nhds t, ∀ i j, X t' i j - X t i j ∈ maximalIdeal U ^ k := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    exact (isCont_self_iff.1 (hij i j)) k t
  filter_upwards [ev] with t' ht'
  exact hΛ k _ _ ht' i j

theorem isCont_map_local {T P B : Type} [TopologicalSpace T] [CommRing P] [CommRing B] [IsLocalRing P]
    [IsLocalRing B] {n : ℕ} {x : T → Mat n P} (hx : IsCont P x) (ψ : P →+* B) [IsLocalHom ψ] :
    IsCont B fun t => (x t).map ψ := by
  apply IsCont.pi; intro i
  apply IsCont.pi; intro j
  exact ((hx.apply i).apply j).localHom ψ

end ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
