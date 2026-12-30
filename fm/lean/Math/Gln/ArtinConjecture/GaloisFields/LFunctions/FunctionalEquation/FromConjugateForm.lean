import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FunctionalEquation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.AnalyticExtension
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.feJ
open ArtinGalois.InducedOftenGood ArtinGalois.CodiscreteFunctionalEquation DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂

lemma two_le_pow (p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) : 2 ≤ p ^ j :=
  hp.two_le.trans (Nat.le_self_pow (by omega) p)

theorem of_fEc (h : FEc) : RankinSelbergCompletedFunctionalEq := by
  unfold RankinSelbergCompletedFunctionalEq
  intro k k' L K _ _ _ _ hS T Tw hB hd
  obtain ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, e₁, he⟩ := h k k' L K hS T Tw hB hd
  refine ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, e₁, ?_⟩
  intro e he' t ht G hG hGL
  obtain ⟨Q, μ, J, α, qq, ω, hμ, hQ, hQ2, hJ, hqq, hqm, hα, hω, hid⟩ := he e he' t ht G hG hGL
  refine ⟨Q, μ, J, α, qq, ω, hμ, hQ, hQ2, hJ, hqq, hqm, hα, hω, ?_⟩
  refine functional_equation_of_codiscrete Q (by linarith) μ (fun m hm => (hGs μ hμ).1 m hm) α qq (fun i => ?_) ϑ hϑ hα G hG ω hid
  obtain ⟨p, j, hp, hj, hq, _⟩ := hqq i
  rw [hq]; exact two_le_pow p j hp hj

end ArtinGaloisProofs.feJ

theorem ArtinGalois.CodiscreteFunctionalEquation.functionalEquationOfCodiscrete_holds : ArtinGalois.CodiscreteFunctionalEquation.FEOfCodiscreteFE := fun h h1 h2 h3 h4 h5 h6 h7 =>
  ArtinGaloisProofs.feJ.of_fEc (h h1 h2 h3 h4 h5 h6 h7)
