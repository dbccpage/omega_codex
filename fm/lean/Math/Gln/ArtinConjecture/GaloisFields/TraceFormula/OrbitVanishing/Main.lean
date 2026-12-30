import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.StabilizerUnimodular
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.Main
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitVanishing.NontrivialCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitVanishing.LatticeInvariantVanishing
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGaloisProofs.NoncontributingOrbitVanishing

theorem ArtinGalois.AutomorphicHeckeAnalysis.OBd.noncontributing_orbit_vanishes : ArtinGalois.AutomorphicHeckeAnalysis.OBd.OrbitVanishingOfUnimodular₂ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.OBd.OrbitVanishingOfUnimodular₂ ArtinGalois.AutomorphicHeckeAnalysis.OBad.NoncontributingOrbitVanishing₂
  intro SU k _ _ g N Φ s₀ E hCS hU hConv hZ hN hE hI
  have := ArtinGaloisProofs.a12_unimod.lcU (k := k) (r := N)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  have := (g.Z N).hU
  set S := s₀.out.1.1 with hS
  set H := Stab g S with hH_def
  have hH : IsClosed (H : Set (AdelicUpperUnipotent k N)) := stab_closed g g.hc.1 S
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  set ν : Measure H := Measure.haar
  have hνi : ν.IsInvInvariant := SU k g N s₀ hCS H ν (fun h => mem_stab g S h) inferInstance
  have hcount : Countable (ArtinGalois.AutomorphicHeckeAnalysis.OBad.UnipotentStabiliserModCentre g s₀) := by
    have h1 : Countable ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) := ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular
    exact Function.Injective.countable (f := fun x : ArtinGalois.AutomorphicHeckeAnalysis.OBad.UnipotentStabiliserModCentre g s₀ =>
      (⟨x.1, x.2.1⟩ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N))) fun x y h =>
      Subtype.ext (congrArg (fun z : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N) => (z : AdelicUpperUnipotent k N)) h)
  have hΓ : ArtinGalois.AutomorphicHeckeAnalysis.OBad.UnipotentStabiliserModCentre g s₀ ≤ H := fun γ hγ => mem_stabiliser_of_mem_rationalStabiliser g s₀ γ hγ
  obtain ⟨h₀, hh₀H, hh₀⟩ := exists_h0 g s₀ hCS hN
  let ξ : H → ℂ := fun h => ((g.Z N).χ h.1.1)⁻¹
  have hξm : ∀ a b, ξ (a * b) = ξ a * ξ b := fun a b => by
    show ((g.Z N).χ (a.1 * b.1).1)⁻¹ = ((g.Z N).χ a.1.1)⁻¹ * ((g.Z N).χ b.1.1)⁻¹
    rw [chi_mul, mul_inv]
  have hξΓ : ∀ γ : (ArtinGalois.AutomorphicHeckeAnalysis.OBad.UnipotentStabiliserModCentre g s₀).subgroupOf H, ξ γ = 1 := fun γ => by
    have h1 : γ.1.1 ∈ ArtinGalois.AutomorphicHeckeAnalysis.OBad.UnipotentStabiliserModCentre g s₀ := γ.2
    have h2 : (γ.1.1 : RamanujanSelberg.G k N) ∈ RationalGeneralLinear k N := h1.1
    show ((g.Z N).χ γ.1.1.1)⁻¹ = 1
    rw [chi_rat _ _ h2, inv_one]
  have hne : ξ ⟨h₀, hh₀H⟩ ≠ 1 := inv_ne_one.2 hh₀
  have hf : ∀ (h : H) (x : AdelicUpperUnipotent k N), ArtinGalois.AutomorphicHeckeAnalysis.OBad.fU g Φ s₀ (h * x) = ξ h * ArtinGalois.AutomorphicHeckeAnalysis.OBad.fU g Φ s₀ x := by
    intro h x
    unfold ArtinGalois.AutomorphicHeckeAnalysis.OBad.fU
    have e1 : g.act s₀.out.1.1 ((h : AdelicUpperUnipotent k N) * x).1 = g.act s₀.out.1.1 x.1 := by
      show g.act S (h.1.1 * x.1) = g.act S x.1
      rw [← ArtinGalois.AutomorphicHeckeAnalysis.OBad.act_mul', show g.act S h.1.1 = S from h.2]
    rw [e1, chi_mul, mul_inv]
    show _ = ((g.Z N).χ h.1.1)⁻¹ * _
    ring
  exact van_abs (G := AdelicUpperUnipotent k N) ArtinGalois.AutomorphicHeckeAnalysis.Wl.xWeil_holds H hH (g.Z N).μU ν (ArtinGalois.AutomorphicHeckeAnalysis.OBad.UnipotentStabiliserModCentre g s₀) hΓ hE ξ hξm hξΓ
    ⟨h₀, hh₀H⟩ hne (ArtinGalois.AutomorphicHeckeAnalysis.OBad.fU g Φ s₀) hf hI
