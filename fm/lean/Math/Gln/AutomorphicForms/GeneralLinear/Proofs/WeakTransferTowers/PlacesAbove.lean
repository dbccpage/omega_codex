import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.UnramifiedCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlacesOverPrimeProof
open GeneralLinearForms.WeakTransferTowers GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

theorem main : NumberFieldPlaces.St_up → PlacesOverPrimeDegreesMultiply := by
  intro hup F E _ _ _ _ _ p V V' fd fd' hV hV' w
  obtain ⟨hp, hm, hf⟩ := hV
  obtain ⟨-, hm', hf'⟩ := hV'
  have hiff : w ∈ V' ↔ w.under (𝓞 F) ∈ V := by
    rw [hm', hm]
    show _ ↔ (p : 𝓞 F) ∈ w.asIdeal.under (𝓞 F)
    rw [Ideal.mem_under, map_natCast]
  refine ⟨hiff, fun hw => ?_⟩
  obtain ⟨-, h1⟩ := hf' w hw
  obtain ⟨-, h2⟩ := hf _ (hiff.1 hw)
  have h3 := ((hup F E).2.2 w).2
  unfold q at h3
  rw [h1, h2] at h3
  have h4 : p ^ fd' w = p ^ (fd (w.under (𝓞 F)) * w.asIdeal.inertiaDeg (𝓞 F)) := by
    rw [pow_mul]; exact_mod_cast h3
  exact Nat.pow_right_injective hp.two_le h4

end GeneralLinearForms.Proofs₂.PlacesOverPrimeProof
