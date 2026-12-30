import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.Vanishing
import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.Stability
import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.Vanishing
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

theorem noncontributing_of_orbit_condition {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (M : Matrix (Fin N) (Fin N) k)
    (h : ¬ ArtinGalois.KA.IsRelevantOrbit g.G.c M) : ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsNonContributing M := by
  unfold ArtinGalois.KA.IsRelevantOrbit at h
  push Not at h
  obtain ⟨u, v, z, hu, hvu, hz, he, hs⟩ := h
  refine ⟨u, v, z, hu, hvu, by rwa [← g.hG], by rwa [bar_eq] at he, fun heq => hs ?_⟩
  exact (g.G.c.fix _).mp (by rw [g.hG]; exact heq)

theorem xVan_of_orb (hO : ArtinGalois.AutomorphicHeckeAnalysis.OBad.OrbVan) : ArtinGalois.AutomorphicHeckeAnalysis.Vn.OrbitVanishingOfUnimodular := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Vn.OrbitVanishingOfUnimodular ArtinGalois.AutomorphicHeckeAnalysis.Vn.Van
  intro hCS hU hSC hConv k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, h₁⟩ := hSC k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, h₂⟩ := hConv k k' L K hS T gc hB g n O hn
  refine ⟨max κ₁ κ₂, fun κ hκ Tw hTw S i μ hμ A hA hN => ?_⟩
  have hc := h₂ κ (le_of_max_le_right hκ) Tw hTw S i μ hμ
  have hs := (h₁ κ (le_of_max_le_left hκ) Tw hTw S i).2
  refine partialIntegral_eq_zero_of_orbits g (S.Φ i μ) A hA hc fun s hsA => ?_
  exact hO k g _ (S.Φ i μ) s hCS hU hc (fun s z hs' hz => hs μ s z hμ hs' hz) (hN s hsA)

theorem xVan_of_hVan (hH : ArtinGalois.AutomorphicHeckeAnalysis.OBad.NoncontributingOrbitVanishing₂) : ArtinGalois.AutomorphicHeckeAnalysis.Vn.OrbitVanishingOfUnimodular := xVan_of_orb (orbVan_of hH)
end ArtinGaloisProofs.NoncontributingOrbits

theorem ArtinGalois.AutomorphicHeckeAnalysis.Vn.yVan_holds : ArtinGalois.AutomorphicHeckeAnalysis.Vn.IrrelevantOrbitVanishingReduction := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Vn.IrrelevantOrbitVanishingReduction
  exact ArtinGaloisProofs.NoncontributingOrbits.xVan_of_hVan

open ArtinGaloisProofs.NoncontributingOrbits in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Vn.xBad_holds : ArtinGalois.AutomorphicHeckeAnalysis.Vn.BadOrbitsOfVanishing := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Vn.BadOrbitsOfVanishing
  intro hSC hConv hV hKA k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, h⟩ := hV hSC hConv k k' L K hS T gc hB g n O hn
  exact ⟨κ₀, fun κ hκ Tw hTw S i μ hμ => h κ hκ Tw hTw S i μ hμ (ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.partBad g _ n)
    (fun s hsA s' u v z hu hvu hz he => bad_stable g n s s' hsA u v z hu hvu hz he)
    (fun s hsA => noncontributing_of_orbit_condition g _ (not_contrib_of_mem_partBad hKA g n s hsA))⟩
