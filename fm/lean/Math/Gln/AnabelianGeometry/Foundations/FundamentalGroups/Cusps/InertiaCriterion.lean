import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.ResidueConstants

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

private lemma valuation_apply_lt_one_of_preserves {K : Type} [Field K] {g : HE.GK K} {w : ValuationSubring (HE.Cl K)}
    (hg : ∀ a, g a ∈ w ↔ a ∈ w) {x : HE.Cl K} (hx : w.valuation x < 1) : w.valuation (g x) < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hi0 : x⁻¹ ≠ 0 := inv_ne_zero h0
  have h1 : 1 < w.valuation x⁻¹ := (w.valuation.one_lt_val_iff hi0).mpr (by rwa [inv_inv])
  have h2 : x⁻¹ ∉ w := by
    rw [← ValuationSubring.valuation_le_one_iff]; exact not_le.mpr h1
  have h3 : (g x)⁻¹ ∉ w := by
    rw [← map_inv₀, hg]; exact h2
  have hgx : (g x)⁻¹ ≠ 0 := inv_ne_zero (by simpa using h0)
  have h4 : 1 < w.valuation (g x)⁻¹ := by
    rw [← ValuationSubring.valuation_le_one_iff] at h3; exact not_le.mp h3
  have := (w.valuation.one_lt_val_iff hgx).mp h4
  rwa [inv_inv] at this

private lemma eq_zero_or_valuation_eq_one_of_pow_eq_self {K : Type} [Field K] (w : ValuationSubring (HE.Cl K)) {x : HE.Cl K} {N : ℕ} (hN : 2 ≤ N)
    (hx : x ^ N = x) : x = 0 ∨ w.valuation x = 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  have h1 : x ^ (N - 1) = 1 := by
    have : x ^ (N - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, hx]
    exact mul_right_cancel₀ h0 this
  have h2 : w.valuation x ^ (N - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact (pow_eq_one_iff_left (by omega)).mp h2

theorem inertIffFixesPlaceAndConstants_holds : InertIffFixesPlaceAndConstants := by
  intro p l _ _ hpl ka K _ _ _ _ _ hKf g w hw
  have hp : p.Prime := Fact.out
  have : CharP ka p := (Algebra.charP_iff ka K p).mpr inferInstance
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hact : HE.act g w = w ↔ ∀ a, g a ∈ w ↔ a ∈ w := by
    constructor
    · intro h a
      have : g a ∈ HE.act g w ↔ g a ∈ w := by rw [h]
      rw [← this]; simp [HE.act, ValuationSubring.mem_comap]
    · intro h
      ext a
      simp only [HE.act, ValuationSubring.mem_comap]
      have := h (g.symm a)
      simp only [AlgEquiv.apply_symm_apply] at this
      show g.symm a ∈ w ↔ a ∈ w
      exact this.symm
  constructor
  · rintro ⟨hpres, hv⟩
    refine ⟨hact.mpr hpres, fun c hc => ?_⟩
    obtain ⟨n, hn, hcn⟩ := hc
    have hN : 2 ≤ p ^ n := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hcw : c ∈ w := by
      rcases eq_zero_or_valuation_eq_one_of_pow_eq_self w hN hcn with h | h
      · rw [h]; exact w.zero_mem
      · exact (ValuationSubring.valuation_le_one_iff w c).mp h.le
    have hd : (g c - c) ^ p ^ n = g c - c := by
      rw [sub_pow_char_pow, ← map_pow, hcn]
    have hlt := hv c hcw
    rcases eq_zero_or_valuation_eq_one_of_pow_eq_self w hN hd with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (ne_of_lt hlt)
  · rintro ⟨hA, hc⟩
    have hg := hact.mp hA
    refine ⟨hg, fun a ha => ?_⟩
    obtain ⟨c, hcK, hac⟩ := ResidueCongruentConstant.res_const hp hKf w hw a ha
    have he : g a - a = g (a - c) - (a - c) := by rw [map_sub, hc c hcK]; ring
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (valuation_apply_lt_one_of_preserves hg hac) hac)

end AffineCurveCorrespondences
end G
end PadicSections
