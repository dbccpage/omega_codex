import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.FiniteVolumeStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.SmoothApproximation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false
open NumberField Filter MeasureTheory Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmoothPeriodConvolution

theorem smoothVectorNonzeroPeriod_of (hF : ArtinGalois.AutomorphicHeckeAnalysis.PeriodDomainFiniteVolume.FinPer) : ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.SmoothVectorNonzeroPeriod := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.SmoothVectorNonzeroPeriod
  intro hI hCj hCi hT hS k _ _ c hc f hs descentField1 hper e π he hU hL hR h0
  obtain ⟨y, hy⟩ := hper
  letI : MeasurableSpace (RamanujanSelberg.G k f.n) := borel _
  haveI : BorelSpace (RamanujanSelberg.G k f.n) := ⟨rfl⟩
  obtain ⟨μ, D, hfc, hsupp, hinv, hD, hne⟩ := hy
  haveI : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hF k c hc f.n f.pos μ D hfc hsupp hinv hD⟩
  have hmem : f.φ ∈ ArtinGalois.Aut.SatakeSpan f.φ :=
    Submodule.subset_span ⟨hs, f.cusp, Eventually.of_forall fun v a h => h⟩
  obtain ⟨φ, eφ⟩ : ∃ φ : RankinSelbergTheory.G k f.n → ℂ, φ = fun g => f.φ (e.symm g * y) := ⟨_, rfl⟩
  have hm : φ ∈ π.1 := by
    have := π.rinv (e y) _ (hR.1 f.φ hmem)
    have h2 : φ = fun g => f.φ (e.symm (g * e y)) := by subst eφ; simp
    rw [h2]
    exact this
  obtain ⟨C, hC⟩ := f.cusp.bdd
  have hP : ∫ x, φ (e x) ∂(μ.restrict D) ≠ 0 := by subst eφ; simpa using hne
  obtain ⟨ψ, h1, h2, h3⟩ := smooth_near f.pos π hU (μ.restrict D) (p := fun x => e x) e.continuous.measurable hm
    (C := C) (fun g => by subst eφ; exact hC _) hP
  exact ⟨ψ, h1, h2, μ, D, hfc, hsupp, hinv, hD, h3⟩

end ArtinGaloisProofs.SmoothPeriodConvolution
