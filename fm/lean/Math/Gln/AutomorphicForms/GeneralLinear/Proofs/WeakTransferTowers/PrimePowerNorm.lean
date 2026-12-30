import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.UnramifiedCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerGeneratorNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WeakTransferTowers

theorem main : NormGeneratesPrimePower := by
  intro F E _ _ _ _ _ w ρ n h
  refine ⟨Algebra.intNorm (𝓞 F) (𝓞 E) ρ, ?_, ?_⟩
  · exact Algebra.algebraMap_intNorm (A := 𝓞 F) (K := F) (L := E) (B := 𝓞 E) ρ
  · haveI : w.asIdeal.IsMaximal := w.isMaximal
    haveI : (w.under (𝓞 F)).asIdeal.IsMaximal := (w.under (𝓞 F)).isMaximal
    haveI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
    rw [← Ideal.relNorm_singleton, ← h, map_pow,
      Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 F)).asIdeal, ← pow_mul]

end GeneralLinearForms.Proofs₂.PrimePowerGeneratorNorm
