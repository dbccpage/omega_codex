import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularFamily.GradedCompletion
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularDiagonal.DiagonalCharacters
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightedGradedCompletion
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {E : PField p}

theorem exists_triangular_family_of_familyH2 [FiniteDimensional ℚ_[p] E] (hF : ArtinAllFieldsProofs.TriangularFamilyFilling.FamilyH2Claim F E) {ι : Type} [Finite ι] (v : ι → WildPrime F)
    (L : Dom E) (c : Bool → ∀ a, Dec (v a).1 → Mat n (PadicAlgCl p))
    (hc : ∀ t a, IsTriQ (c t a)) (hE : ∀ t a g i k, c t a g i k ∈ E) :
    ∃ (B : Dom E) (i : L →ₐ[IntegerSubring₂ E] B) (ρ : ∀ a, Dec (v a).1 → Mat n B), IsLocalHom i ∧ (∀ a, IsLift (ρ a) ∧ IsTri (ρ a)) ∧
      ∀ t (l : L.Pt), ∃ b : B.Pt, (∀ x, b.f (i x) = l.f x) ∧ ∀ a g, (ρ a g).map b.f = c t a g := by
  choose r hr hrc using fun t a => IsLiftQ.int (hc t a).toIsLiftQ (hE t a)
  have hv (t a g i k) : ((r t a g i k : IntegerSubring₂ E) : PadicAlgCl p) = c t a g i k := by rw [← hrc t a g]; rfl
  have hr' (t a) : IsLift (r t a) ∧ IsTri (r t a) :=
    ⟨hr t a, ⟨fun g i k o => Subtype.ext (by rw [hv]; exact (hc t a).tri g i k o),
      fun g hg i => Subtype.ext (by rw [hv]; exact (hc t a).tors g hg i)⟩⟩
  have hav (t a) : Pairwise fun i k => ∃ g, ((r t a g i i : IntegerSubring₂ E) : PadicAlgCl p) ≠ toQ (F.ε g.1) * ((r t a g k k : IntegerSubring₂ E) : PadicAlgCl p) :=
    fun i k hik => by simpa only [hv] using (hc t a).avoids hik
  obtain ⟨e, δ, he, hX, hδ, hδ0, hδe⟩ := ArtinAllFieldsProofs.TriangularDiagonalCharacters.exists_chars v r hr'
  obtain ⟨h, lam, hlam, hh, -, hend⟩ := ArtinAllFieldsProofs.TriangularFamilyFilling.exists_offDiagonal_fill_of_familyH2 hF v r hr' hav e he hX δ hδ hδ0 hδe
  obtain ⟨B, i, ρ, hi, hρ, hpt⟩ := grade L v r hr' e he h hh lam hlam hend
  refine ⟨B, i, ρ, hi, hρ, fun t l => ?_⟩
  obtain ⟨b, hb, hρb⟩ := hpt t l
  exact ⟨b, hb, fun a g => by rw [hρb, ← hrc t a g]⟩

end ArtinAllFieldsProofs.WeightedGradedCompletion
