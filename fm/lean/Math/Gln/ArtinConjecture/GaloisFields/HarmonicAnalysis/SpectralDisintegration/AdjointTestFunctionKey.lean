import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.KernelSwapKey
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.DefsKey
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key09
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem countable_rationalPoints₃ : Countable (RationalGeneralLinear k r) := by
  have : Countable (GL (Fin r) k) := Function.Injective.countable
    (f := fun g : GL (Fin r) k => (fun i j => g.val i j : Fin r → Fin r → k))
    fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  exact (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype

variable [IsTotallyComplex k]

theorem testFunction_star_inv {Sg : Finset (RamanujanSelberg.Pl k)} {β : RamanujanSelberg.G k r → ℂ} (hT : IsAdelicTestFunction₂ Sg β) :
    IsAdelicTestFunction₂ Sg (fun g => star (β g⁻¹)) := by
  have := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  obtain ⟨h1, h2, h3, ⟨L, hL, hL1, hL2⟩, h5⟩ := hT
  refine ⟨?_, ?_, ?_, ⟨L, hL, ?_, ?_⟩, ?_⟩
  · exact ArtinGaloisProofs.BoundedMeasurableKey.isSmoothAlongFlows_star h2
  · refine (ArtinGaloisProofs.BoundedMeasurableKey.smo_iff_aSmo _).2 ?_
    simp only [inv_inv]
    exact ArtinGaloisProofs.BoundedMeasurableKey.isSmoothAlongFlows_star h1
  · exact (ArtinGaloisProofs.BoundedMeasurableKey.testFunction_hasCompactSupport_comp_inv ⟨h1, h2, h3, ⟨L, hL, hL1, hL2⟩, h5⟩).comp_left (g := star) (star_zero _)
  · intro u hu1 hu2 g
    have := hL2 u hu1 hu2 g
    simp only at this ⊢
    rw [this]
  · intro u hu1 hu2 g
    simp only [inv_inv]
    rw [hL1 u hu1 hu2 g]
  · intro v hv
    refine ⟨fun g hg => ?_, fun x hx g => ?_⟩
    · have hb : β g⁻¹ ≠ 0 := fun h0 => hg (by simp only [h0, star_zero])
      have := (h5 v hv).1 _ hb
      rw [map_inv] at this
      exact (RamanujanSelberg.KO v r).inv_mem_iff.1 this
    · simp only
      rw [mul_inv_rev, ← map_inv, ArtinGaloisProofs.EigenfunctionModule₂.beta_left Sg β ⟨h1, h2, h3, ⟨L, hL, hL1, hL2⟩, h5⟩ v hv _
        ((RamanujanSelberg.KO v r).inv_mem hx)]

end ArtinGaloisProofs.SpectralDisintegrationKey
