import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.ClosedSubgroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.InvariantMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.ConstantTerms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.FunctionsAndClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Completeness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.HilbertSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Smoothing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.DoubleSmoothing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Orthogonality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.GeneratedSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.HilbertSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Decomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Temperedness
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

omit [AdeleTopologyProperties k] in
theorem character (hn : 0 < n) (π : CuspRep k n) : ∃! η, IsUnitary η ∧ ∀ φ ∈ π.1, Central η φ := by
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨_, φ, i, rfl⟩ := π
  obtain ⟨η, c, e, -⟩ := (adelic_analysis_character_statement k).1 ⟨n, hn, φ, i.1⟩
  refine ⟨η, ⟨⟨c.cont, c.abs, c.triv⟩, fun ψ m z => m.2.1 z _ (e z)⟩, fun η' h => MonoidHom.ext fun z => ?_⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 i.1.ne
  exact mul_right_cancel₀ hg ((h.2 φ (MultOne.self_mem i.1) z g).symm.trans (e z g))

theorem spectrum : End := fun k _ _ n hn => by
  have := s_Ra_adelesLocallyCompact k
  refine ⟨(MultOne.multiplicityOne k n hn).1, character hn, fun μ η hμ hη => ?_⟩
  have h2 := quotientProbabilityMeasure_of_isInvariant hn hμ (isClosed_rational_central_subgroup hn)
  have h3 := constantTerms_of_isInvariant_isUnitary hn hμ hη h2
  have h4 := cuspSpaceDictionary_of_constantTerms hn hμ hη h2 h3
  have h5 := cuspidalCompleteness_of_constantTerms hn hμ hη h2 h3
  have h7 := cuspidalSmoothing_of_complete hn hμ hη h2 h3 h5
  have h9 := cuspidal_spectrum_orthogonality hn hμ hη h2
  obtain ⟨H, _, _, _, _, U, J, hs⟩ := cuspidal_hilbert_space hn hμ hη h2 h3 h4 h5
  exact ⟨h4.1, H, _, _, ‹_›, U, J, hs,
    cuspidal_spectrum_decomposition hn hμ hη h2 h3 h4 h7 (double_smoothing_cusp_form hn hμ hη h2 h3 h7) h9 hilbert_sum_multiplicity_one hs (cusp_form_generated_space hn hμ hη h2 h3 h4 h9 hs)⟩

theorem tempered (K : Type) [Field K] [NumberField K] (h : KunzeStein.Plain K) : Tempered K := cuspidal_vectors_tempered spectrum K h
end GeneralLinearForms.Spectrum
