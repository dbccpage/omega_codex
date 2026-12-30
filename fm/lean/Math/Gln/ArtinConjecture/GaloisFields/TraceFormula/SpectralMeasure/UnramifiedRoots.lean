import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.FrobeniusTraces
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.SphericalParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.UnramifiedRoots
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.Pair ArtinGalois.Aut

theorem fam_ex (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (hf : Sph f.φ) : ∃ φ, ArtinGalois.Par.OfForm r f φ := by
  obtain ⟨φ, θ, hθ, -⟩ := (hT.comp a ε r hL k (ArtinGalois.Par.single f) fun _ => hf).1
  exact ⟨θ ⟨0, Nat.one_pos⟩, hθ ⟨0, Nat.one_pos⟩⟩

theorem A_roots (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k)
    (hf : Sph f.φ) (v : RamanujanSelberg.Pl k) (b : Multiset ℂ) (hb : ArtinGaloisProofs.SatakeRangeMeasurable.A f v b) :
    ∀ j, ps (roots f v) j = ps b j := by
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  obtain ⟨φ, hφ⟩ := fam_ex hT hL f hf
  obtain ⟨ψ, hψ, h0, hs⟩ := hb
  have hw : ArtinGalois.Aut.Unr v f.φ := ⟨hf, ψ, hψ, h0, b, hs⟩
  obtain ⟨Φ0, hΦ0⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob (LocalCorrespondence.lf v)
  have hfd := (ArtinGaloisProofs.i2.form_data hT hNP hL f hf φ hφ v hw Φ0 hΦ0).2.2
  obtain ⟨ψ', hc, hv, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span hψ h0 hs
  let g : RamanujanSelberg.Form k := ⟨f.n, f.pos, ψ', hc⟩
  have hgs : Sph g.φ := by
    filter_upwards [hf, hu] with u hfu hu'
    obtain ⟨a', ha'⟩ := hfu
    exact ⟨a', hu' a' ha'⟩
  have hnear : ArtinGalois.Pair.Near f g := by
    filter_upwards [hf, hu] with u hfu hu'
    obtain ⟨a', ha'⟩ := hfu
    intro m _
    simp only [ArtinGalois.Pair.cuspFormDatum]
    rw [ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne ha', ArtinGaloisProofs.e_tw.sat_eq hc.ne (hu' a' ha')]
  have hg := (hNP a ε r hL k f φ hφ).1 g hgs hnear
  have hroots := ((hNP a ε r hL k g φ hg).2.1 v b hv).2 Φ0 hΦ0
  obtain ⟨bb, d, hbb⟩ := ArtinGaloisProofs.i2.exists_eigenbasis_of_isSemisimple _ ((φ.fin v).ss Φ0)
  intro j
  show ((roots f v).map (· ^ j)).sum = (b.map (· ^ j)).sum
  rw [hfd j, ← hroots, ArtinGaloisProofs.i2.sum_pow_roots _ bb d hbb]
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
