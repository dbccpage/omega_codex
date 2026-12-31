import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.SplitGroup
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.AveragingOperators
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.UnipotentAveraging
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison

instance scAd {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) (n : ℕ) :
    SecondCountableTopology (GL (Fin n) (w.adicCompletion F)) := ArtinGaloisProofs.LocalAveragingAdjoint.gSC (LocalCorrespondence.lf w) n
instance lcAd {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) (n : ℕ) :
    LocallyCompactSpace (GL (Fin n) (w.adicCompletion F)) := ArtinGaloisProofs.LocalAveragingAdjoint.gLC (LocalCorrespondence.lf w) n
instance bGT' {k : Type} [Field k] [NumberField k] (T : Finset (RamanujanSelberg.Pl k)) (n : ℕ) : BorelSpace (GT T n) := ⟨rfl⟩

section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem psi_one (P0 : Subgroup G) (ψ0 : G → ℂ) (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q)
    (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1) : ψ0 1 = 1 := by
  have h1 := hmul 1 P0.one_mem 1 P0.one_mem
  rw [mul_one] at h1
  have h0 : ψ0 1 ≠ 0 := by intro h; have := hn 1 P0.one_mem; rw [h, norm_zero] at this; exact zero_ne_one this
  exact (mul_eq_left₀ h0).1 h1.symm

theorem psi_inv (P0 : Subgroup G) (ψ0 : G → ℂ) (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q)
    (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1) (p : G) (hp : p ∈ P0) : ψ0 p⁻¹ = (ψ0 p)⁻¹ := by
  have h := hmul p hp p⁻¹ (P0.inv_mem hp)
  rw [mul_inv_cancel, psi_one P0 ψ0 hmul hn] at h
  have h0 : ψ0 p ≠ 0 := by intro h'; have := hn p hp; rw [h', norm_zero] at this; exact zero_ne_one this
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem inv_eq_conj (z : ℂ) (hz : ‖z‖ = 1) : z⁻¹ = (starRingEnd ℂ) z := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp

theorem int_inv (μ0 : Measure G) (hinv : μ0.map (fun g => g⁻¹) = μ0) (F : G → ℂ) :
    ∫ p, F p ∂μ0 = ∫ p, F p⁻¹ ∂μ0 := by
  have := (MeasurableEquiv.inv G).measurableEmbedding.integral_map (μ := μ0) F
  have e : Measure.map (⇑(MeasurableEquiv.inv G)) μ0 = μ0 := hinv
  rw [e] at this; exact this
end gen
end ArtinGaloisProofs.SplitPairEmbedding
