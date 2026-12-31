import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {I : Type} [Finite I]

theorem bundle_torsion (hL : X.IsLevel L) (c : I → Chart X.ι L) (hn : ∀ i, (c i).tube.Nonempty)
    (hc : ∀ z, ∃ i, emb X.Φ z ∈ (c i).tube) (hg : ∀ z, ∃ i, z ∈ (c i).gen) {y : AddChar L ℂ} (hy : IsOfFinOrder y) (l : L) (r : ℕ)
    (f : List I → (n × X.Φ → ℂ) → ℂ)
    (hf : ∀ s, s.length = r + 1 → f s ∈ bundle y (meet (fun i => (c i).gen) s) ∩ X.small 1 (meet (fun i => (c i).tube) s))
    (h0 : ∀ s, s.length = r + 2 → Set.EqOn (cob f s) 0 (meet (fun i => (c i).gen) s)) :
    ∃ b : List I → (n × X.Φ → ℂ) → ℂ,
      (∀ s, s.length = r → b s ∈ unaugmented (fun s => bundle y (meet (fun i => (c i).gen) s) ∩ X.small 1 (meet (fun i => (c i).tube) s)) s) ∧
      ∀ s, s.length = r + 1 → (y l - 1) • f s - cob b s ∈ X.small 0 (meet (fun i => (c i).tube) s) := 
  (CechAcyclicity.torsion_cm hL.lat hL.tors c hc hy l r f hf h0).imp fun _ h => ⟨h.1, fun s hs x hx => by
    rw [h.2 s hs fun i hi => (c i).tube_subset_gen (hx i hi)]; rfl⟩

end ArtinSoluble.Z.K.CMTypeData
