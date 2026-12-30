import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.RepresentationOfForm
set_option autoImplicit false
open Filter

theorem ArtinGalois.HidaTowerFiniteness.strongMultiplicityOne_unramified_holds : ArtinGalois.HidaTowerFiniteness.SMOUnr := by
  unfold ArtinGalois.HidaTowerFiniteness.SMOUnr
  intro K _ n φ φ' _ hc' hs hs' hev w a ha
  obtain ⟨ψ, hψ, hne, hsat⟩ := ha
  refine ⟨ψ, ?_, hne, hsat⟩
  have hs0 : ∀ᶠ v in Filter.cofinite, ∃ b, RamanujanSelberg.Sat v φ b := hs
  have key : ArtinGalois.Aut.SatakeSpan φ ≤ ArtinGalois.Aut.SatakeSpan φ' := by
    unfold ArtinGalois.Aut.SatakeSpan
    refine Submodule.span_mono ?_
    rintro χ ⟨_, hχc, hχ⟩
    refine ⟨hs', hχc, ?_⟩
    filter_upwards [hχ, hev, hs0] with u h1 h2 h3
    obtain ⟨b, hb⟩ := h3
    intro c hc
    have e : b = c := ArtinGaloisProofs.FormLocalComponentsFinite.sat_unique hc'.ne (h2 b hb) hc
    subst e
    exact h1 b hb
  exact key hψ
