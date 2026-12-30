import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
theorem smooth_sections_holds : FlatSectionsOperatorsOfInputs := by
  intro hBas hOp hSm hSecB hBump hKop hAppr hHkT hExistsKTypeSpace K _ _ r m π hm T Hf d sec hT hH hS
  obtain ⟨hct, hinj, hpres⟩ := hSecB K r m π hm T Hf d sec hT hH hS
  refine ⟨fun t₀ => ?_, fun v hv => ⟨fun t w k hk => ?_, fun f hf => ?_⟩⟩
  · obtain ⟨V, hV, hA⟩ := hAppr hOp hSm K (∑ i, m i) d (sec t₀) (hinj t₀) (fun w => (hct t₀ w).1)
    obtain ⟨η, hη, hc, hb⟩ := hBump hSm K (∑ i, m i) V hV
    obtain ⟨o, ho, hs, hp, -⟩ := hKop hBas hOp hSm K (∑ i, m i) η hη
    obtain ⟨A, hPA⟩ := hpres o (hp hc T hT.fd)
    refine ⟨η, o, A, hη, ho, hs, hPA, hA η (A t₀) hη hb fun w => ?_⟩
    have hl : IsBorelLocallyBounded (sec t₀ w) := (hOp K (∑ i, m i)).1 _ (hct t₀ w).1
    rw [← ho _ hl, hPA.2]
  · exact ((hExistsKTypeSpace hBas K (∑ i, m i)).2.1 T _ hT.fd (hct t w).2).2 v hv k hk
  · obtain ⟨o, ho, hact⟩ := hHkT K (∑ i, m i) T v hT hv f hf
    obtain ⟨A, hPA⟩ := hpres o ho
    exact ⟨o, A, hPA, hact⟩
end IsobaricSumTheory
end
