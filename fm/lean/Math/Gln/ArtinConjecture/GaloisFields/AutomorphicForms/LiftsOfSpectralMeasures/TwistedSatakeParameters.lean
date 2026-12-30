import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.ZeroingInjective
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.ShiftOrbits
import Gln.ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.NormTwistSpherical
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CountabilityOfCuspForms.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ps_map_mul (a : Multiset ℂ) (c : ℂ) (j : ℕ) : ps (a.map (· * c)) j = ps a j * c ^ j := by
  unfold ps; rw [Multiset.map_map]
  simp only [Function.comp_def, mul_pow]
  exact Multiset.sum_map_mul_right

theorem cpow_j (v : RamanujanSelberg.Pl k) (s : ℝ) (j : ℕ) :
    ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I * j) = (((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I)) ^ j := by
  rw [show (s : ℂ) * I * j = j * ((s : ℂ) * I) by ring, Complex.cpow_nat_mul]

theorem zero_map (a : Multiset ℂ) (h0 : (0 : ℂ) ∉ a) {c : ℂ} (hc : c ≠ 0) : (0 : ℂ) ∉ a.map (· * c) := fun h => by
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h
  rcases mul_eq_zero.1 hz0 with h1 | h1
  · exact h0 (h1 ▸ hz)
  · exact hc h1

theorem qc_ne (v : RamanujanSelberg.Pl k) (s : ℝ) : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((s : ℂ) * I) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (q_ne v)]; exact Complex.exp_ne_zero _

theorem tw_sat (f g : RamanujanSelberg.Form k) (hf : Sph f.φ) (hg : Sph g.φ) (u : ℝ)
    (H : EqAtAlmostAllPlaces (cuspFormDatum g) fun w j => cuspFormDatum f w j * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I * j)) :
    g.n = f.n ∧ ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a →
      RamanujanSelberg.Sat w g.φ (a.map (· * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I))) := by
  have hev : ∀ᶠ w in cofinite, ∃ af ag, RamanujanSelberg.Sat w f.φ af ∧ RamanujanSelberg.Sat w g.φ ag ∧
      ag = af.map (· * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I)) := by
    filter_upwards [H, hf, hg] with w hw hsf hsg
    obtain ⟨af, haf⟩ := hsf
    obtain ⟨ag, hag⟩ := hsg
    refine ⟨af, ag, haf, hag, ?_⟩
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hag)
      (zero_map _ (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne haf) (qc_ne w _)) fun j hj => ?_
    have := hw j hj
    unfold ArtinGalois.Pair.cuspFormDatum at this
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hag, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f haf, cpow_j] at this
    rw [this, ps_map_mul]
  haveI : Infinite (RamanujanSelberg.Pl k) := ArtinGaloisProofs.e_e51.infinite_places₄ k
  obtain ⟨w, af, ag, haf, hag, he⟩ := hev.exists
  refine ⟨?_, hev.mono fun w h a ha => ?_⟩
  · rw [← hag.1, ← haf.1, he, Multiset.card_map]
  · obtain ⟨af, ag, haf, hag, he⟩ := h
    rw [(ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha).symm.trans (ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f haf), ← he]; exact hag

theorem near_sat (f g : RamanujanSelberg.Form k) (hf : Sph f.φ) (hg : Sph g.φ) (h : Near f g) :
    f.n = g.n ∧ ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a ↔ RamanujanSelberg.Sat w g.φ a := by
  have hev : ∀ᶠ w in cofinite, ∃ af ag, RamanujanSelberg.Sat w f.φ af ∧ RamanujanSelberg.Sat w g.φ ag ∧ af = ag := by
    filter_upwards [h, hf, hg] with w hw hsf hsg
    obtain ⟨af, haf⟩ := hsf
    obtain ⟨ag, hag⟩ := hsg
    refine ⟨af, ag, haf, hag, ?_⟩
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne haf) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hag) fun j hj => ?_
    have := hw j hj
    unfold ArtinGalois.Pair.cuspFormDatum at this
    rwa [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hag, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f haf] at this
  haveI : Infinite (RamanujanSelberg.Pl k) := ArtinGaloisProofs.e_e51.infinite_places₄ k
  obtain ⟨w, af, ag, haf, hag, he⟩ := hev.exists
  refine ⟨by rw [← hag.1, ← haf.1, he], hev.mono fun w h a => ?_⟩
  obtain ⟨af, ag, haf, hag, he⟩ := h
  constructor
  · intro ha; rw [(ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha).symm.trans (ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f haf), he]; exact hag
  · intro ha; rw [(ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g ha).symm.trans (ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hag), ← he]; exact haf

end ArtinGaloisProofs.SpectralLiftPlaceIndependence
