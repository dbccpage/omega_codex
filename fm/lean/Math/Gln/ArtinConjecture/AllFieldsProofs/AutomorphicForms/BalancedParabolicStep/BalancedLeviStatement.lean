import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.PureWeightDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open AutomorphicCohomology

def BalancedLeviFactors : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (S : Finset (AdelicSymplecticBasics.Pl E)) (a b : ℕ)
    (φ : TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
    (θ' : MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ →ₐ[ℂ] ℂ) (w : ℝ),
    IsSat φ → IsBalancedOfWeight w (a + b) (heckeEigensystemOfHom (θ'.comp φ)) →
    IsBalancedOfWeight (w - 2 * b) a (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl)))) ∧
      IsBalancedOfWeight w b (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr))))

end ArtinAllFieldsProofs.P3_11
