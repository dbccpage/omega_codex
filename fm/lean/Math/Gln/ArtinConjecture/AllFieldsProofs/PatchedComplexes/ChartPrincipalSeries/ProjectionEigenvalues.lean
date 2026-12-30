import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.KoszulExactness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesRelations.Norm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem pi_kill (N n : ℕ) : ∀ (X : Side p K) (R ι : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] [Fintype ι] (g : ι → Gen K) (η : ι → R[X]) I,
    Fintype.card ι ≤ n → IsChart p g η I → ∀ δ : Fin N → (Af K)ˣ →* Rˣ, (∀ i a, (δ i a : R) - 1 ∈ I) →
    (∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1)) →
    (∀ c : perm R (iwQ p N g), (piMap X g η δ).hom (Submodule.Quotient.mk c) = (norm p N R g ≫ toPs X g δ).hom c) ∧
      ∀ x, chartKoszulOperator g η δ x ≫ piMap X g η δ = 0 :=
  fun X _ _ _ _ _ _ _ _ _ _ hc _ hd hη => ⟨ArtinAllFieldsProofs.PrincipalSeriesBaseFunction.piMap_mk X hc hd hη, ArtinAllFieldsProofs.PrincipalSeriesBaseFunction.kos_zero X hc hd hη⟩

end ArtinAllFieldsProofs.ChartPrincipalSeriesMap
