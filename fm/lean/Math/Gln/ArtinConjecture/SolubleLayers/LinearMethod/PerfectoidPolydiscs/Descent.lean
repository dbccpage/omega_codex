import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.CompactCovers
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S}
variable {k : ℤ}
theorem IsCover.exact_of_map [CompactSpace Γ] (h : IsCover ρ f Z' Z) {φ : AlexanderSpanierDeRhamCochain p R} (hφ : deRhamComplex.Closed Z k φ)
    (h0 : deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map f φ)) : deRhamComplex.Exact Z k φ :=
  let ⟨_, ch, n⟩ := h0.2; let ⟨b, ch, n, _⟩ := Desc.compare h hφ ch n; ⟨hφ.deg, b, ch, n⟩
theorem IsCover.descend [CompactSpace Γ] (h : IsCover ρ f Z' Z) {ψ : AlexanderSpanierDeRhamCochain p S} (hψ : deRhamComplex.Closed Z' k ψ)
    (inv : ∀ γ, deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map (ρ γ) ψ - ψ)) : ∃ φ, deRhamComplex.Closed Z k φ ∧ deRhamComplex.Exact Z' k (ψ - AlexanderSpanierDeRhamCochain.map f φ) := by
  obtain ⟨φ, ch, n, s, e⟩ := Desc.compare (k := k + 1) (ψ := ψ) h .zero (by simpa using hψ.1) fun y m => by simpa using hψ.2 y m
  rw [add_sub_cancel_right] at ch e
  have : deRhamComplex.Exact Z' k (s.foldr (Desc.mean ρ · ·) ψ - ψ) := s.foldrRecOn _ (motive := fun χ => deRhamComplex.Exact Z' k (χ - ψ)) (by rw [sub_self]; exact .zero)
    fun _ a N _ => Desc.exact_mean N fun γ => by simpa only [map_sub, sub_add_sub_cancel] using (a.map (Desc.proper_act h.toIsAction γ)).add (inv γ)
  exact ⟨φ, ⟨ch, fun x m => by simpa using n x m⟩, by simpa only [sub_sub_sub_cancel_left] using e.sub this⟩
end ArtinSoluble.L.BerkovichSpaces
