import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.NullFrontiers
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem phi_nonempty (X : Setup K N) : Nonempty X.Φ := by
  have h1 : 0 < Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card]; exact Module.finrank_pos
  obtain ⟨σ₀⟩ := Fintype.card_pos_iff.1 h1
  by_cases h : σ₀ ∈ X.Φ
  · exact ⟨⟨σ₀, h⟩⟩
  · exact ⟨⟨_, (not_not.1 (mt (X.typ σ₀).2 h))⟩⟩

theorem card_pos (X : Setup K N) : 0 < Fintype.card X.ι := by
  have hΦ : 0 < Fintype.card X.Φ := Fintype.card_pos_iff.2 (phi_nonempty X)
  have hN := X.pos
  simp only [Setup.ι, Fintype.card_prod, Fintype.card_fin]
  positivity

theorem closure_sub (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {σ : Fin (Fintype.card X.ι) → X.Z}
    (h : X.orient o σ ≠ 0) : closure (X.openSimplexCone σ) ⊆ (lin X σ) '' Set.Ici 0 := by
  have hemb := LinearMap.isClosedEmbedding_of_injective (lin_inj X o h)
  have hC : IsClosed ((lin X σ) '' Set.Ici 0) := hemb.isClosedMap _ isClosed_Ici
  refine closure_minimal ?_ hC
  rintro y ⟨t, ht, rfl⟩
  exact ⟨t, fun j => (ht j).le, lin_apply X σ t⟩

theorem zero_not_cone (X : Setup K N) : (0 : X.H) ∉ X.cone := by
  intro h
  obtain ⟨σ₀⟩ := phi_nonempty X
  have hp := (h σ₀).dotProduct_mulVec_pos (x := Pi.single ⟨0, X.pos⟩ 1) (by
    intro h0; have := congrFun h0 ⟨0, X.pos⟩; simp at this)
  have hz : hm ((0 : X.H) σ₀) = 0 := by ext a b; simp [hm]
  rw [hz] at hp
  simp at hp

theorem meets_of_face (X : Setup K N) (c' : ℝ) {n m : ℕ} (e : n = m + 1) (σ : Fin n → X.Z) (k : Fin (m + 1))
    (h : MeetsT X c' (fun a => σ (e ▸ k.succAbove a))) : MeetsT X c' σ := by
  subst e
  obtain ⟨t, ht, i, hi, hs⟩ := h
  refine ⟨k.insertNth 0 t, fun j => ?_, k.succAbove i, by simpa using hi, ?_⟩
  · induction j using k.succAboveCases with
    | x => simp
    | p a => simpa using ht a
  · rw [Fin.sum_univ_succAbove _ k]
    simpa using hs

theorem meets_of_openSimplexCone (X : Setup K N) {σ : Fin (Fintype.card X.ι) → X.Z} {z : X.Z} (c' : ℝ)
    (hl : z.1 ∈ X.openSimplexCone σ) (ht : z.2 = X.tag σ) (hs : ¬ X.Short c' z) :
    MeetsT X c' σ := by
  obtain ⟨t, htp, hz⟩ := hl
  have hd := card_pos X
  refine ⟨t, fun j => (htp j).le, ⟨0, hd⟩, htp _, ?_⟩
  have : z = (∑ j, t j • (σ j).1, (σ ⟨0, hd⟩).2) := by
    rw [Prod.ext_iff]; refine ⟨hz, ?_⟩; rw [ht, Setup.tag, dif_pos hd]
  rwa [← this]

theorem meets_of_closure (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {σ : Fin (Fintype.card X.ι) → X.Z}
    {z : X.Z} (c' : ℝ) (hor : X.orient o σ ≠ 0) (hcomp : ∀ i j, (σ i).2 = (σ j).2) (hc : z.1 ∈ X.cone)
    (hl : z.1 ∈ closure (X.openSimplexCone σ)) (ht : z.2 = X.tag σ) (hs : ¬ X.Short c' z) : MeetsT X c' σ := by
  obtain ⟨t, htp, hz⟩ := closure_sub X o hor hl
  rw [lin_apply] at hz
  have hd := card_pos X
  have : ∃ i, 0 < t i := by
    by_contra hn
    push Not at hn
    have h0 : ∀ j, t j = 0 := fun j => le_antisymm (hn j) (htp j)
    apply zero_not_cone X
    rw [← hz] at hc
    simpa [h0] using hc
  obtain ⟨i, hi⟩ := this
  refine ⟨t, htp, i, hi, ?_⟩
  have : z = (∑ j, t j • (σ j).1, (σ i).2) := by
    rw [Prod.ext_iff]; refine ⟨hz.symm, ?_⟩; rw [ht, Setup.tag, dif_pos hd, hcomp]
  rwa [← this]

end ArtinGaloisProofs.FineTriangulationFan
