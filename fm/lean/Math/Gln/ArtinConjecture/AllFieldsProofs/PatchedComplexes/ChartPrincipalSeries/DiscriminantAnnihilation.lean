import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.KoszulExactness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem kill (N n : ℕ) : ∃ k : ℕ, ∀ (X : Side p K) (R ι : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] [Fintype ι] (g : ι → Gen K) (η : ι → R[X]) I,
    Fintype.card ι ≤ n → IsChart p g η I → ∀ δ : Fin N → (Af K)ˣ →* Rˣ, (∀ i a, (δ i a : R) - 1 ∈ I) →
    (∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1)) →
    ∀ l : List (ι × Fin N), l.Nodup → (∀ a, a ∈ l) → ∀ i : ℤ, i + 1 < 0 →
      Kill (disc (fun j i => (δ i (g j).ϖ : R)) ^ k)
        ((Kos.cones l).obj (Kos.of (one.obj (chart p N g η)) fun a => one.map (chartKoszulOperator g η δ a))).C i :=
  ⟨1, fun X R ι _ _ _ _ g η I _ h δ _ _ l hn hl i hi => by
    rw [pow_one]
    exact ArtinAllFieldsProofs.KoszulCohomologyAnnihilator.main h _ δ (fun _ _ => rfl) l hn hl i hi⟩

end ArtinAllFieldsProofs.ChartPrincipalSeriesMap
