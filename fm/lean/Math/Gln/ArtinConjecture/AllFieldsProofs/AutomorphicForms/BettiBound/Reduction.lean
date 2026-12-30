import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Lemmas
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_BettiOf
open ThetaMeasures LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

lemma two_mul_pow (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) :
    2 * 2 ^ AutomorphicCohomology.lz E (n + 1) = 2 ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1)) := by
  have : Nonempty (AutomorphicRepresentationsGL.CP E) := ⟨⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩⟩
  have h : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1) := Nat.mul_pos Fintype.card_pos n.succ_pos
  rw [← pow_succ']
  congr 1
  unfold AutomorphicCohomology.lz
  omega

theorem main : ThetaMeasures.BettiOf := by
  unfold ThetaMeasures.BettiOf
  intro hMk hCoh hHarm hClassStatement₃
  unfold ThetaMeasures.Betti
  intro E _ _ N wt V _ _ ρ p m S T _ _ a θ Pi v x h1 h2 hN h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hB : BettiBoundHypotheses wt ρ p m S a θ Pi v x := ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨iG, iF, ⟨M⟩⟩ := hMk E n wt V ρ p m S T a θ Pi v x hB
  refine hCoh E n wt V ρ p m S T a θ Pi v x (2 ^ AutomorphicCohomology.lz E (n + 1)) hB M ?_
  intro s nn f hf hI
  rw [two_mul_pow]
  have hg : ∀ k, ∃ g : Fin (nn k) → M.u.M.Y, k ∈ s →
      (∀ i, g i ∈ Y3x M.u M.Zs (principalCongruenceLevel₄ E (n + 1) m) p m x k) ∧ LinearIndependent ℂ g := by
    intro k
    by_cases hk : k ∈ s
    · obtain ⟨g, hg⟩ := hHarm E n wt V ρ p m S T a θ Pi v x hB M k (nn k) (f k) (hf k hk) (hI k hk)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose g hg using hg
  exact hClassStatement₃ E n wt V ρ p m S T a θ Pi v x hB M s nn g (fun k hk => (hg k hk).1) (fun k hk => (hg k hk).2)

end ArtinAllFieldsLemmas.JO3_d11_BettiOf

theorem ThetaMeasures.bettiOf_holds : ThetaMeasures.BettiOf := ArtinAllFieldsLemmas.JO3_d11_BettiOf.main
