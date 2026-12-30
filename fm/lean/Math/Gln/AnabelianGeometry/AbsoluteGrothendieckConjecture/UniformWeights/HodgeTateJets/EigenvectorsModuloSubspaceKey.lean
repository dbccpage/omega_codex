import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.StableSubspaceEigenvectorsKey

namespace AbsoluteGrothendieck.UniformWeights.Jet
noncomputable section

theorem hodgeTateJets_keyQ {K V J L : Type} [Field K] [AddCommGroup V] [Module K V] (A : J → V →+ V) (τ : J → K →+* K)
    (hA : ∀ (σ : J) (c : K) (v : V), A σ (c • v) = τ σ c • A σ v) (lam : L → J → K) (S B : Submodule K V)
    (hS : ∀ σ : J, ∀ v ∈ S, A σ v ∈ S) (hB : ∀ σ : J, ∀ v ∈ B, A σ v ∈ B) (f : V) (hf : f ∈ S)
    (hE : f ∈ Submodule.span K {v : V | ∃ k : L, ∀ σ : J, A σ v - lam k σ • v ∈ B}) :
    f ∈ Submodule.span K {v : V | v ∈ S ∧ ∃ k : L, ∀ σ : J, A σ v - lam k σ • v ∈ B} ⊔ B := by
  let A' : J → (V ⧸ B) →+ (V ⧸ B) := fun σ =>
    QuotientAddGroup.map B.toAddSubgroup B.toAddSubgroup (A σ) fun v hv => hB σ v hv
  have hq : ∀ σ v, A' σ (B.mkQ v) = B.mkQ (A σ v) := fun _ _ => rfl
  have hiff : ∀ k v, (∀ σ, A' σ (B.mkQ v) = lam k σ • B.mkQ v) ↔ ∀ σ, A σ v - lam k σ • v ∈ B := fun k v =>
    forall_congr' fun σ => by rw [hq, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have h1 := hodgeTateJets_key A' τ (fun σ c v => by
      obtain ⟨v, rfl⟩ := B.mkQ_surjective v
      rw [← map_smul, hq, hq, hA, map_smul]) lam (S.map B.mkQ) (by
      rintro σ _ ⟨v, hv, rfl⟩
      exact ⟨A σ v, hS σ v hv, rfl⟩) (B.mkQ f) ⟨f, hf, rfl⟩ (by
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span B.mkQ hE)
      rintro _ ⟨v, ⟨k, hk⟩, rfl⟩
      exact ⟨k, (hiff k v).2 hk⟩)
  have h2 : B.mkQ f ∈ (Submodule.span K
      {v : V | v ∈ S ∧ ∃ k : L, ∀ σ : J, A σ v - lam k σ • v ∈ B}).map B.mkQ := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨⟨v, hv, rfl⟩, k, hk⟩
    exact ⟨v, ⟨hv, k, (hiff k v).1 hk⟩, rfl⟩
  rw [← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_comm] at h2
  exact h2

end
end AbsoluteGrothendieck.UniformWeights.Jet
