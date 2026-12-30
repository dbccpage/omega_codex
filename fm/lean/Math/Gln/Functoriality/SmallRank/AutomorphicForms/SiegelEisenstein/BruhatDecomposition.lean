import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.IntertwiningOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.BruhatRationalCosets
section
open Matrix Module NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelIntertwiningOperator
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f : AdelicUnitaryNN E n → ℂ}

set_option synthInstance.maxHeartbeats 400000 in
theorem tr {P : Submodule ℂ (AdelicUnitaryNN E n → ℂ)} (S : Setup π) (f : AdelicUnitaryNN E n → ℂ) (s : ℂ) (w : AdelicUnitaryNN E n → ℂ)
    (h : UnitaryHeckeSmoothing.heightPowerMul s (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂(S.ν ⟨n, S.hn, le_rfl⟩)) ∈ P) :
    (S.data f).flatSection s ((S.data f).IntertwiningOperator ((S.data f).flatSection s w)) ∈ P := by
  rw [eM]; exact h
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem tM : IntertwiningExchangesSections := by
  intro hB E _ _ _ n hU hn hs π S du f hf hfd hbd
  obtain ⟨tIwa, tSieg, tHt, tMeas, tD4, tDec⟩ := hB
  have hHt : StHt E (EvenUnitaryIndex n) := tHt E (EvenUnitaryIndex n)
  have hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (tIwa E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU).1
  have hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) (S.ν ⟨n, S.hn, le_rfl⟩) (S.F ⟨n, S.hn, le_rfl⟩) := S.q ⟨n, S.hn, le_rfl⟩
  refine ⟨fun s hσ w hw => ?_, fun s hσ w hw => ?_⟩
  · exact tr (P := 𝒲 π f true) S f s w (M_span hs S hK hHt.2.2.1 hHt.1 hf (bd_of hs S hbd false) hq hσ w hw).2
  · exact tr (P := 𝒲 π f false) S f s w (M_span hs S hK hHt.2.2.1 hHt.1 hf (bd_of hs S hbd true) hq hσ w hw).2
end UnitaryWhittaker.SiegelIntertwiningOperator
end
end
section
namespace UnitaryWhittaker
theorem tBruhat : TBruhat := bruhat_of SiegelIntertwiningOperator.tM
end UnitaryWhittaker
end
