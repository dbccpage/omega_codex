import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.Discriminant
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.ProjectionEigenvalues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open CategoryTheory Polynomial _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFieldsProofs.ChartPrincipalSeriesMap

theorem pi_surj_main {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (N n : ℕ) (X : Side p K) (R ι : Type)
    [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] [Fintype ι] (g : ι → Gen K) (η : ι → R[X]) (I : Ideal R)
    (hn : Fintype.card ι ≤ n) (hc : IsChart p g η I) (δ : Fin N → (Af K)ˣ →* Rˣ) (hd : ∀ i a, (δ i a : R) - 1 ∈ I)
    (hτ : ∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1)) (w : ps X (pQ g) δ) :
    ∃ y : chart p N g η, disc (fun j i => (δ i (g j).ϖ : R)) • w = (piMap X g η δ).hom y := by
  obtain ⟨c, hw⟩ := Phi_surj X hc hd w
  obtain ⟨E, hE⟩ := norm_disc (N := N) X hc hd
  refine ⟨Submodule.Quotient.mk (E c), ?_⟩
  rw [(pi_kill N n X R ι g η I hn hc δ hd hτ).1 (E c)]
  refine Subtype.ext (funext fun y => ?_)
  change disc (fun j i => (δ i (g j).ϖ : R)) • w.1 y = ((toPs X g δ).hom ((norm p N R g).hom (E c))).1 y
  rw [toPs_val X hc hd, hE, Pi.smul_apply, hw]

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
