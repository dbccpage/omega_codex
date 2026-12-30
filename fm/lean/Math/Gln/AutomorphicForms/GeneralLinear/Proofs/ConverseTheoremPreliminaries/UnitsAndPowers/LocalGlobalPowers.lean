import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.IntegralPowers

open NumberField IsDedekindDomain Filter RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGlobalPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.TowerIntegers

theorem main : RankinSelbergIntegrals.St_ok0 → PrimeOrderCharacters.St_cheb → NumberFieldPlaces.St_up → NumberFieldPlaces.St_unr → NumberFieldPlaces.St_q3 → Hk.St_gal → PowerInExtensionOfPowerModAlmostAll := by
  intro hok hcheb hup hunr hq3 hgal k L _ _ _ _ _ N ζ x hN hζ h
  obtain ⟨⟨d, hd⟩, x0, hx0⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (𝓞 k)) x
  have hd0 : (algebraMap (𝓞 k) k d) ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact nonZeroDivisors.ne_zero hd
  have hx0' : algebraMap (𝓞 k) k x0 = algebraMap (𝓞 k) k d * x := by
    rw [hx0]; exact Algebra.smul_def d x
  set X0 : 𝓞 k := x0 * d ^ (N - 1) with hX0
  have hX : algebraMap (𝓞 k) k X0 = x * (algebraMap (𝓞 k) k d) ^ N := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [hX0, map_mul, map_pow, hx0', Nat.add_sub_cancel]; ring
  have h' : ∀ᶠ v : Pl k in cofinite, ∃ a0 : 𝓞 k, a0 ^ N - X0 ∈ v.asIdeal := by
    filter_upwards [h] with v hv
    obtain ⟨a, ha⟩ := hv
    refine loc v N hN X0 (a * algebraMap (𝓞 k) k d) ?_
    have : (a * algebraMap (𝓞 k) k d) ^ N - ((X0 : 𝓞 k) : k) = (algebraMap (𝓞 k) k d) ^ N * (a ^ N - x) := by
      change _ - algebraMap (𝓞 k) k X0 = _
      rw [hX]; ring
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (v.valuation_le_one d) N)) ha
  have h'' : ∀ᶠ w : Pl L in cofinite, ∃ a : 𝓞 L, a ^ N - algebraMap (𝓞 k) (𝓞 L) X0 ∈ w.asIdeal := by
    filter_upwards [FinitePlacePullback.pull hup (K := L) h'] with w hw
    obtain ⟨a0, ha0⟩ := hw
    refine ⟨algebraMap (𝓞 k) (𝓞 L) a0, ?_⟩
    have : algebraMap (𝓞 k) (𝓞 L) (a0 ^ N - X0) ∈ w.asIdeal := ha0
    rwa [map_sub, map_pow] at this
  obtain ⟨z, hz⟩ := int_self hok hcheb hup hunr hq3 hgal N hN ζ hζ _ h''
  rw [coe_algebraMap] at hz
  have hz' : z ^ N = algebraMap k L (x * (algebraMap (𝓞 k) k d) ^ N) := by rw [hz, ← hX]
  have hdL : algebraMap k L (algebraMap (𝓞 k) k d) ≠ 0 := by rwa [Ne, map_eq_zero]
  refine ⟨z / algebraMap k L (algebraMap (𝓞 k) k d), ?_⟩
  rw [div_pow, hz', map_mul, map_pow, mul_div_assoc, div_self (pow_ne_zero _ hdL), mul_one]

end GeneralLinearForms.Proofs₂.LocalGlobalPowers
