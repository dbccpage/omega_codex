import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.LocalConditionBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

theorem tau_mem_D (v : F.Prime) (hv : ¬ Wild v) : ((tau v : F.G) : 𝔾 p) ∈ v.place.D := by
  have hex : ∃ g : F.G, Place.IsTau F.G v.place ↑g ∧ (v.place.I ≤ F.G → v.place.tame ↑g = 1) := by
    by_cases hI : v.place.I ≤ F.G
    · obtain ⟨τ, hτ, h1⟩ := Place.tame_surjOn (w := v.place) hv 1
      exact ⟨⟨τ, hI hτ⟩, ⟨⟨hτ, hI hτ⟩, fun σ _ => by rw [h1]; exact one_dvd _⟩, fun _ => h1⟩
    · obtain ⟨τ, hτ⟩ := Place.exists_isTau (w := v.place) F.K hv
      exact ⟨⟨τ, (Subgroup.mem_inf.1 hτ.1).2⟩, hτ, fun h => absurd h hI⟩
  unfold tau
  exact Place.I_le_D _ (Subgroup.mem_inf.1 (Classical.epsilon_spec hex).1.1).1

theorem frob_mem_D (v : F.Prime) : ((frob v : F.G) : 𝔾 p) ∈ v.place.D := by
  have hex : ∃ g : F.G, Place.IsFrob F.G v.place ↑g := by
    obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K v.place
    exact ⟨⟨φ, hφ.1⟩, hφ⟩
  unfold frob
  exact (Classical.epsilon_spec hex).mem_D

theorem coboundaries_le_selmerLocalCondition_le_cocycles [IsLocalRing R] [Finite R] {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (i : LevelPrime S) :
    B1 (traceZeroAdjointRep hP.rep) (pl i).D ≤ SelmerLocalCondition₂ P hP.rep i ∧ SelmerLocalCondition₂ P hP.rep i ≤ Z1 (traceZeroAdjointRep hP.rep) (pl i).D :=
  lc_le_fin hP (fun i hw => tau_mem_D i.1 hw) (fun i _ => frob_mem_D i.1) i

end ArtinAllFieldsProofs.TraceZeroAdjointModule
