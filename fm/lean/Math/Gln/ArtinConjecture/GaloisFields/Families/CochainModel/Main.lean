import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModelFromResolutions
import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.MatrixComplex
set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.CochainModelStabilisers

theorem reps_disj {X : Type} [Group X] (A U : Subgroup X) {r0 : ℕ} (g0 : Fin r0 → X)
    (hc : ∀ x, ∃ i, ∃ a ∈ A, ∃ u ∈ U, x = a * g0 i * u) :
    ∃ (r : ℕ) (g : Fin r → X), (∀ x, ∃ i, ∃ a ∈ A, ∃ u ∈ U, x = a * g i * u) ∧
      (∀ i i', ∀ a ∈ A, ∀ u ∈ U, g i' = a * g i * u → i = i') := by
  classical
  let rel : Fin r0 → Fin r0 → Prop := fun i i' => ∃ a ∈ A, ∃ u ∈ U, g0 i' = a * g0 i * u
  have rsymm : ∀ i i', rel i i' → rel i' i := by
    rintro i i' ⟨a, ha, u, hu, e⟩
    exact ⟨a⁻¹, A.inv_mem ha, u⁻¹, U.inv_mem hu, by rw [e]; group⟩
  have rtrans : ∀ i i' i'', rel i i' → rel i' i'' → rel i i'' := by
    rintro i i' i'' ⟨a, ha, u, hu, e⟩ ⟨b, hb, v, hv, e'⟩
    exact ⟨b * a, A.mul_mem hb ha, u * v, U.mul_mem hu hv, by rw [e', e]; group⟩
  let S : Finset (Fin r0) := Finset.univ.filter (fun i => ∀ i', i' < i → ¬ rel i' i)
  refine ⟨S.card, fun k => g0 (S.orderEmbOfFin rfl k), ?_, ?_⟩
  · intro x
    obtain ⟨i0, a, ha, u, hu, rfl⟩ := hc x
    have hne : (Finset.univ.filter (fun i => rel i i0)).Nonempty :=
      ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, A.one_mem, 1, U.one_mem, by group⟩⟩
    have hm : rel ((Finset.univ.filter (fun i => rel i i0)).min' hne) i0 :=
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hmS : (Finset.univ.filter (fun i => rel i i0)).min' hne ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i' hi' hr => ?_⟩
      have h2 : rel i' i0 := rtrans _ _ _ hr hm
      exact absurd (Finset.min'_le _ i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)) (not_le.2 hi')
    have hr : (Finset.univ.filter (fun i => rel i i0)).min' hne ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmS
    obtain ⟨k, hk⟩ := hr
    obtain ⟨b, hb, v, hv, e⟩ := hm
    refine ⟨k, a * b, A.mul_mem ha hb, v * u, U.mul_mem hv hu, ?_⟩
    simp only [hk, e]; group
  · intro k k' a ha u hu e
    have hkS := S.orderEmbOfFin_mem rfl k
    have hk'S := S.orderEmbOfFin_mem rfl k'
    have hr : rel (S.orderEmbOfFin rfl k) (S.orderEmbOfFin rfl k') := ⟨a, ha, u, hu, e⟩
    apply (S.orderEmbOfFin rfl).injective
    rcases lt_trichotomy (S.orderEmbOfFin rfl k) (S.orderEmbOfFin rfl k') with hlt | heq | hgt
    · exact absurd hr ((Finset.mem_filter.1 hk'S).2 _ hlt)
    · exact heq
    · exact absurd (rsymm _ _ hr) ((Finset.mem_filter.1 hkS).2 _ hgt)

end ArtinGaloisProofs.CochainModelStabilisers

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.ccModelInN_holds : ArtinGalois.Fam.CcModelInN := by
  unfold ArtinGalois.Fam.CcModelInN
  intro hOps hDec hFP
  unfold ArtinGalois.Fam.CcModelIn
  intro B D c W0 n j cc hcc htf hT0
  obtain ⟨_, hop, hcpt⟩ := hOps.1 B D n cc hcc
  obtain ⟨r0, g0, hc0⟩ := hDec B D (LevelSubgroup D n cc) hop hcpt
  obtain ⟨r, g, hcov, hdis⟩ := ArtinGaloisProofs.CochainModelStabilisers.reps_disj (iK D).range (LevelSubgroup D n cc) g0 (fun x => by
    obtain ⟨i, γ, u, hu, e⟩ := hc0 x
    exact ⟨i, iK D γ, ⟨γ, rfl⟩, u, hu, e⟩)
  have hcov' : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ LevelSubgroup D n cc, x = iK D γ * g i * u := fun x => by
    obtain ⟨i, a, ⟨γ, rfl⟩, u, hu, e⟩ := hcov x
    exact ⟨i, γ, u, hu, e⟩
  have hdis' : ∀ i i' γ, ∀ u ∈ LevelSubgroup D n cc, g i' = iK D γ * g i * u → i = i' :=
    fun i i' γ u hu e => hdis i i' (iK D γ) ⟨γ, rfl⟩ u hu e
  exact ⟨ArtinGaloisProofs.CochainModelStabilisers.finMod hcov' hdis' (fun i => (hFP B D n cc (g i) hcc htf).choose) hT0⟩
