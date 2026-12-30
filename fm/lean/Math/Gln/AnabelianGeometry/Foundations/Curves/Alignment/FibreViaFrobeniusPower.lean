import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Alignment.GenericPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FixedElements

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem valuationSubring_pow_mem_iff₈ {F : Type} [Field F] (u : ValuationSubring F) (x : F) {k : ℕ} (hk : k ≠ 0) :
    x ^ k ∈ u ↔ x ∈ u := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_pow]
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    exact absurd h (not_le.2 (one_lt_pow₀ h' hk))
  · intro h
    exact pow_le_one₀ zero_le' h

theorem boundedFibersFixedElement_of_constantExtension (hKk : boundedFibersConstantExtension) : boundedFibersFixedElement := by
  intro p hp ka1 K1 _ _ _ _ _ hK1 y hyfix hyn
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K1 p := charP_of_injective_algebraMap (algebraMap ka1 K1).injective p
  have : CharP (HE.Cl K1) p := charP_of_injective_algebraMap (algebraMap K1 (HE.Cl K1)).injective p
  have hpN : ∀ N : ℕ, p ^ N ≠ 0 := fun N => pow_ne_zero _ hp.ne_zero
  obtain ⟨N, hN⟩ := CrossedMapsToPoints.geometricFixedHasPowerInCompositum_holds p hp ka1 K1 hK1 y hyfix
  have htn : y ^ (p ^ N) ∉ HE.kSet (K := K1) p := by
    rintro ⟨m, hm, h⟩
    apply hyn
    refine ⟨m, hm, ?_⟩
    have e : (y ^ p ^ m) ^ p ^ N = (y ^ p ^ N) ^ p ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h0 : (y ^ (p ^ m) - y) ^ (p ^ N) = 0 := by rw [sub_pow_char_pow, e, h, sub_self]
    exact sub_eq_zero.1 ((pow_eq_zero_iff (hpN N)).1 h0)
  obtain ⟨D, hD⟩ := hKk p hp ka1 K1 hK1 _ hN htn
  refine ⟨D, fun w X hX hXu => hD (w ^ (p ^ N)) X ?_ ?_⟩
  · intro u hu u' hu' heq
    by_contra hne
    obtain ⟨y', hy'fix, hy'⟩ := hX hu hu' hne
    obtain ⟨N', hN'⟩ := CrossedMapsToPoints.geometricFixedHasPowerInCompositum_holds p hp ka1 K1 hK1 y' hy'fix
    apply hy'
    have h1 : (⟨y' ^ (p ^ N'), hN'⟩ : ConstantFieldCompositum₃ ka1 K1) ∈ CrossedMapsToPoints.placeBelowCompositum₂ ka1 u ↔
        (⟨y' ^ (p ^ N'), hN'⟩ : ConstantFieldCompositum₃ ka1 K1) ∈ CrossedMapsToPoints.placeBelowCompositum₂ ka1 u' := by rw [heq]
    simp only [CrossedMapsToPoints.placeBelowCompositum₂, ValuationSubring.mem_comap, IntermediateField.algebraMap_apply] at h1
    rw [valuationSubring_pow_mem_iff₈ u y' (hpN N'), valuationSubring_pow_mem_iff₈ u' y' (hpN N')] at h1
    exact h1
  · intro u hu
    obtain ⟨hne, hlt⟩ := hXu u hu
    refine ⟨hne, ?_⟩
    have e : y ^ (p ^ N) - ((w ^ (p ^ N) : HR.kF (K := K1) p) : HE.Cl K1) = (y - (w : HE.Cl K1)) ^ (p ^ N) := by
      rw [sub_pow_char_pow]
      simp
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le' hlt (hpN N)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
