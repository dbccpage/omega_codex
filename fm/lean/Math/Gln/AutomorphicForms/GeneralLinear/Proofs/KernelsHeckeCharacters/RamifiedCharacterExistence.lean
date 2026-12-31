import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.PrescribedLocalBehaviour
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RamifiedCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters

theorem main : ConverseTheoremPreliminaries.ExistsCharacterWithLocalComponents → ChevalleyCongruencePrime → St_ch0 := by
  intro hxch hchv k _ _ v S N ζ hN hζ hv
  obtain ⟨T, hdj, hT⟩ := hchv k S N hN
  have hζ1 : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne_zero).mp h1
  obtain ⟨χ, κ, hc, hinf, hun, hκ⟩ := hxch k S T (fun u => if u = v then ζ else 1) 0 hdj (fun u _ => by
    beta_reduce; split_ifs
    · exact hζ1
    · exact norm_one) (fun x hx h1 => by
    have h2 : ∏ u ∈ S, (if u = v then ζ else 1) ^ placeOrder₆ u x = ζ ^ placeOrder₆ v x := by
      rw [Finset.prod_eq_single v (fun u _ hne => by rw [if_neg hne, one_zpow]) (fun h => absurd hv h), if_pos rfl]
    obtain ⟨c, hc⟩ := hT x hx h1 v
    rw [h2, hc, zpow_mul, zpow_natCast, hζ, one_zpow]
    simp [om])
  refine ⟨T, χ, κ, hdj, hc, hinf, fun u hu => (hun u hu).1, by rw [hκ v hv, if_pos rfl], fun u hu => ?_⟩
  rw [hκ u (Finset.mem_of_mem_erase hu), if_neg (Finset.ne_of_mem_erase hu)]

end GeneralLinearForms.Proofs₂.RamifiedCharacterExistence
