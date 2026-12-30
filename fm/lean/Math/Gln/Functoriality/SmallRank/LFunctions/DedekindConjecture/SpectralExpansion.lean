import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LatticeSpectralExpansion
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
open MeasureTheory
open scoped Classical Matrix.Norms.Operator
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula (SmI Gam AdelicUnipotentRadicals Triv IsLocallyConstantCompactSupport₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace LatticeSpectralExpansion
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem compactlySupported_tensorFunction {α : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} (h : SmI α) (h' : IsLocallyConstantCompactSupport₂ A) : IsContinuousCompactSupport₇ (tf α A) :=
  have := (SimpleTraceFormula.soft K n).lgA
  have : T2Space (G K n) := inferInstance
  have : R1Space (G K n) := T2Space.r1Space
  ⟨(((SimpleTraceFormula.soft K n).smoothInverse α h).1.comp continuous_fst).mul (h'.1.continuous.comp continuous_snd),
    HasCompactSupport.intro (h.1.isCompact.prod h'.2) fun x hx => not_not.1 fun z =>
      hx ⟨subset_tsupport _ (mul_ne_zero_iff.1 z).1, subset_tsupport _ (mul_ne_zero_iff.1 z).2⟩⟩
theorem bd (h : SmoothingLinearBound) {c : ℝ} {μ : Measure (G K n)} {D} {α : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} (s : IsHaarFundamentalDomainSetting c μ D)
    (hα : SmI α) (hA : IsLocallyConstantCompactSupport₂ A) : ∃ C : ℝ, ∀ f ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∀ g,
      ‖∫ x, tf α A x * f (g * x) ∂μ‖ ≤ C * (eLpNorm f 2 (μ.restrict D)).toReal := by
  obtain ⟨U, -, hU⟩ := h K n c μ D α A s hα hA
  obtain ⟨C, -, hC⟩ := hU 0
  refine ⟨C, fun f hf g => ?_⟩
  have := (hC f hf).2.2 0 le_rfl (g * (RankinSelbergTheory.uI 1, 1)⁻¹)
  rwa [norm_iteratedFDeriv_zero, RankinSelbergTheory.lc, inv_mul_cancel_right] at this
end LatticeSpectralExpansion
theorem diagonalSpectralExpansion (h : SmoothingLinearBound) : DiagonalSpectralExpansion₂ := by
  intro K _ _ n c μ D α β υ A B u s hα hβ hυ hA hB hu _ cb
  obtain ⟨C, hC⟩ := LatticeSpectralExpansion.bd h s hα hA
  obtain ⟨C', hC'⟩ := LatticeSpectralExpansion.bd h s hβ hB
  obtain ⟨hn, hc, hμ, hD⟩ := s
  have S := SimpleTraceFormula.soft K n
  have := S.lgA
  have := S.cnt c
  have := S.uhA μ hμ
  obtain ⟨b1, -, b3, -, b5, b6, -⟩ := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n c μ D hD hn hc
  obtain ⟨ι, i, p, φ, ψ, r1, r2⟩ := LatticeSpectralExpansion.main hD (S.disc hn c hc) ((S.fd hn c hc μ hμ).2 D hD) S.closed
    (fun p : {π : Cusp K (Fin n) // Triv c π} => p.1.1) (fun p => ((b1 _).2 ⟨p.1, rfl, p.2⟩).1)
    (fun Z hZ => let ⟨π, t, e⟩ := (b3 Z).1 hZ; ⟨⟨π, t⟩, e⟩) b5 b6
    (LatticeSpectralExpansion.compactlySupported_tensorFunction hυ hu) (LatticeSpectralExpansion.compactlySupported_tensorFunction hα hA) (LatticeSpectralExpansion.compactlySupported_tensorFunction hβ hB) cb hC hC'
  exact ⟨ι, i, fun j => (p j).1, φ, ψ, fun j => ⟨(p j).2, r1 j⟩, r2⟩
end DedekindConjecture
