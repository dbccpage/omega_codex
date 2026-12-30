import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem hasWitness_of_root (B : Bases O A) (a n : ℕ)
    (h : ∀ v : WildPrime D.K, ∃ γ : Gal.Dec v.1 →ₜ* Multiplicative ℤ_[p], (∃ g, γ g = 1 ∧ D.K.σ g.1 ≠ 0) ∧
      ∀ g i, γ g = 1 → (uP O D Unit n).δ v g i - 1 ∈ B.root a n) :
    MC.HasWitness (B.pt a n) := by
  obtain ⟨𝔯, -, -, -, e, e'⟩ := B.of_root a n
  intro v
  obtain ⟨γ, w, H⟩ := h v
  refine ⟨γ, w, fun g i hg => ?_⟩
  have ok : (disc n).Ok := disc_ok
  have key := H g i hg
  have e₁ : ((uP O D Unit n).toLoc.hom O) ((RankInduction₂.uL O D.K n).δ v g i) = (uP O D Unit n).δ v g i :=
    congrArg (fun P : Loc D.K n _ => P.δ v g i) (RankInduction₂.Loc.map_hom (O := O) (P := (uP O D Unit n).toLoc) fun a => Pl.uP_mem' (.inl (.loc a)))
  have e₂ : (((uP O D Unit n).toChain (disc n)).hom O) ((uP O D Empty n).δ v g i) = (uP O D Unit n).δ v g i :=
    congrArg (fun P : Pl D Empty n _ => P.δ v g i) (Pl.map_hom (O := O) (Pl.toChain_mem ok (Pl.uP_mem' (O := O) (D := D) (J := Unit) (n := n))))
  rw [← e', Ideal.mem_comap, map_sub, map_one, e₂]
  rw [← e₁, ← map_one ((uP O D Unit n).toLoc.hom O), ← map_sub, ← Ideal.mem_comap, ← e, Ideal.mem_comap, map_sub, map_one, e₁] at key
  exact key

end ArtinAllFieldsProofs.GrowthAtP
