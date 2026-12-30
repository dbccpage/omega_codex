import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SmoothedCuspidalDecay
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay
open UnitaryWhittaker.UnitaryCuspidalDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem rapid_decay_of_iwasawa [LinearOrder ι] (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) (hMs : StMeas u) : SiegelRootLowerBound u := by
  intro μ hμ α hα
  haveI := hμ
  obtain ⟨-, -, K2, hK2, H⟩ := d4test (μ := μ) u hI hH hMs hα
  refine ⟨K2, hK2, fun Ω c r hΩ => ?_⟩
  obtain ⟨r', -, H1⟩ := H Ω c r hΩ
  refine ⟨r', fun M hM => ?_⟩
  obtain ⟨C, -, H2⟩ := H1 M hM
  exact ⟨C, fun φ B B0 hφ hL => (H2 φ B B0 hφ hL).2⟩
theorem stDec [LinearOrder ι] (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hSg : StSieg u) (hH : StHt E ι) (hMs : StMeas u) :
    StDec u := by
  intro μ hμ
  haveI := hμ
  refine ⟨fun α hα => cuspDec u hI hH hMs hα, fun D hD K2 hK2 => l2U u hH hMs hD hK2, fun U hU => ?_, fun D hD => ?_⟩
  · obtain ⟨α, h1, -, -, h4, h5, h6⟩ := approxU (μ := μ) hU
    exact ⟨α, h1, h4, h5, h6⟩
  obtain ⟨hR, -, hDfin⟩ := hMs.2.2.2.1 μ hμ
  haveI := hR
  have sm : LocalHarmonicAnalysis.Smoother (ΓU S) u.𝒩 μ D := fun U hU => by
    obtain ⟨α, hT, ac, as, hsup, h0, h1⟩ := approxU (μ := μ) hU
    refine ⟨α, ac, as, hsup, h0, h1, fun φ hφ => ?_⟩
    obtain ⟨K2, hK2, H⟩ := cuspDec (μ := μ) u hI hH hMs hT
    obtain ⟨Ω, c, hΩ, hcov⟩ := hSg
    obtain ⟨C2, r, C20, hl2⟩ := l2U u hH hMs hD hK2
    obtain ⟨C, hC⟩ := H Ω c r 0 hΩ
    refine ⟨C * (C2 * (eLpNorm φ 2 (μ.restrict D)).toReal), fun g => ?_⟩
    obtain ⟨γ, hγ, t, ht⟩ := hcov g
    have aut : Aut φ := ⟨hφ.1, hφ.2.1⟩
    have := hC φ _ (by positivity) aut (hl2 φ aut hφ.2.2.1) hφ.2.2.2 (γ * g) t ht
    rw [convolution_rational_mul₂ aut hγ] at this
    simpa [cv] using this
  exact ⟨sm, LocalHarmonicAnalysis.specAbs hD hMs.2.2.1 (hDfin D hD) sm⟩
theorem tD4 : IwasawaDecompositionAll → UnitarySiegelSetAll → THt → UnitaryMeasureAll → UnitaryAuxiliaryBoundAll := fun hI hS hH hM E _ _ _ ι _ _ S u hU => by
  exact @rapid_decay_of_iwasawa E _ _ _ ι _ _ S (LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective) u (hI E ι S u hU) (hH E ι) (hM E ι S u hU)
theorem tDec : IwasawaDecompositionAll → UnitarySiegelSetAll → THt → UnitaryMeasureAll → UnitaryAuxiliaryBoundAll → TDec := fun hI hS hH hM _ E _ _ _ ι _ _ S u hU => by
  exact @stDec E _ _ _ ι _ _ S (LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective) u (hI E ι S u hU) (hS E ι S u hU) (hH E ι) (hM E ι S u hU)
end UnitaryWhittaker
