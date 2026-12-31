import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.GaussRingInertia
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ValuationRingsOfClosure
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GaussRingExtension

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums RationalSubfieldSection SecGcInstI0.P HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

theorem comap_valuation_lt_one_iff {F E : Type} [Field F] [Field E] (g : F →+* E) (W : ValuationSubring E) (x : F) :
    (W.comap g).valuation x < 1 ↔ W.valuation (g x) < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, Ne, Ne, GaussRingUniqueExtension₃.val_one_comap]

theorem valuation_ringEquiv_lt_one_iff₄ {F : Type} [Field F] (W : ValuationSubring F) (φ : F ≃+* F)
    (hφ : ∀ a, φ a ∈ W ↔ a ∈ W) (a : F) : W.valuation (φ a) < 1 ↔ W.valuation a < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, W.valuation_le_one_iff, W.valuation_le_one_iff, hφ, Ne, Ne,
    GaussRingUniqueExtension₃.val_one_iff, GaussRingUniqueExtension₃.val_one_iff, ← map_inv₀, hφ, hφ, map_ne_zero_iff _ φ.injective]

theorem valuation_eq_one_of_pow_eq_one₁₀ {F : Type} [Field F] (W : ValuationSubring F) (a : F) (n : ℕ) (hn : n ≠ 0)
    (h : W.valuation a ^ n = 1) : W.valuation a = 1 := by
  rcases lt_trichotomy (W.valuation a) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le' h1 hn))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hn))

theorem rootOfUnity_mem_valuationSubring₂ (u : ValuationSubring (HE.Cl K)) (N : ℕ) (hN0 : N ≠ 0) (ζ : HE.Cl K)
    (hζ : ζ ^ N = 1) : ζ ∈ u := by
  rcases u.mem_or_inv_mem ζ with h | h
  · exact h
  have e : ζ ^ (N - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0), hζ]
  have e2 : ζ = (ζ ^ (N - 1))⁻¹ := eq_inv_of_mul_eq_one_right e
  rw [e2, ← inv_pow]
  exact pow_mem h _

theorem rootOfUnity_eq_one_of_residue_eq_one (u : ValuationSubring (HE.Cl K)) (N : ℕ)
    (hN : ((N : ℕ) : IsLocalRing.ResidueField u) ≠ 0) (ζ : HE.Cl K) (hζ : ζ ^ N = 1) (hζu : ζ ∈ u)
    (hres : IsLocalRing.residue u ⟨ζ, hζu⟩ = 1) : ζ = 1 := by
  by_contra hne
  have hsum : ∑ j ∈ Finset.range N, ζ ^ j = 0 := by
    have h := mul_geom_sum ζ N
    rw [hζ, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  have hs : ∑ j ∈ Finset.range N, (⟨ζ, hζu⟩ : u) ^ j = 0 := by
    apply Subtype.ext
    simp [hsum]
  have h2 := congrArg (IsLocalRing.residue u) hs
  simp only [map_sum, map_zero, map_pow, hres, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at h2
  exact hN h2

end AffineCurveCorrespondences
end G
end PadicSections
