import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.DegreeModPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.IntermediateField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.DegreeInvariance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.GaloisGenerator

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem max_zero_neg_mul {c d : ℤ} (hc : 0 ≤ c) : max 0 (-(c * d)) = c * max 0 (-d) := by
  rcases le_total 0 d with h | h
  · rw [max_eq_left (by nlinarith), max_eq_left (by linarith), mul_zero]
  · rw [max_eq_right (by nlinarith), max_eq_right (by linarith)]; ring

theorem fdeg_le_fdeg_pow {K F : Type} [Field K] [Field F] [Algebra K F] (hK : IsAlgClosed K)
    (hF : IsFunField K F) {g : ℕ} (hg : IsGenus K F g) (y : F) {l : ℕ} (hl : 0 < l) :
    functionDegree₂ K F y ≤ functionDegree₂ K F (y ^ l) := by
  by_cases hy : IsAlgebraic K y
  · obtain ⟨c, hc⟩ := hF.2.2 y hy
    rw [← hc, (fdegFacts_of_deg_poleDivisor K F (g : ℤ) (fdeg_eq_deg_poleDivisor K F (g : ℤ)) hK hF hg).1 c]
    exact Nat.zero_le _
  · have hy0 : y ≠ 0 := ne_zero_of_not_isAlgebraic hy
    have hyl : ¬ IsAlgebraic K (y ^ l) := fun h => hy (IsAlgebraic.of_pow hl h)
    obtain ⟨-, hunif, hdivex, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
    obtain ⟨D, hD⟩ := hdivex y hy0
    have hDl : IsDivOf K F (y ^ l) ((l : ℤ) • D) := by
      intro V t ht
      rw [map_pow, hD V t ht, ← zpow_natCast, ← zpow_mul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have k1 := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F (g : ℤ)) hK hF hg hunif hdeg hL0 hy hD
    have k2 := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F (g : ℤ)) hK hF hg hunif hdeg hL0 hyl hDl
    have hp : poleDiv ((l : ℤ) • D) = (l : ℤ) • poleDiv D := by
      ext V
      simp only [poleDiv, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
      exact max_zero_neg_mul (Nat.cast_nonneg l)
    have h0 : 0 ≤ (poleDiv D).deg :=
      divisor_deg_nonneg fun V => by simp [poleDiv]
    have : (functionDegree₂ K F y : ℤ) ≤ functionDegree₂ K F (y ^ l) := by
      rw [k1, k2, hp, deg_smul_eq_mul_deg]
      have : (1 : ℤ) ≤ l := by exact_mod_cast hl
      nlinarith
    exact_mod_cast this

theorem functionDegree_root_le {K F T : Type} [Field K] [Field F] [Algebra K F] [Field T] [Algebra F T]
    (hK : IsAlgClosed K) (hF : IsFunField K F) {M M' : IntermediateField F T} (hMM' : M ≤ M')
    [FiniteDimensional F M] [FiniteDimensional F M'] {l : ℕ} (hl : 0 < l) (y : T) (hy : y ∈ M')
    (hyl : y ^ l ∈ M) :
    (letI := intermediateConstantsAlgebra (K := K) M'; functionDegree₂ K M' ⟨y, hy⟩) ≤
      Module.finrank F M' * (letI := intermediateConstantsAlgebra (K := K) M; functionDegree₂ K M ⟨y ^ l, hyl⟩) := by
  letI kM := intermediateConstantsAlgebra (K := K) M
  letI kM' := intermediateConstantsAlgebra (K := K) M'
  letI aMM' := ptTwGenusUpB_alg hMM'
  letI mMM' : Module M M' := aMM'.toModule
  haveI htowF : IsScalarTower F M M' := ptTwGenusUpB_tower hMM'
  haveI htow : IsScalarTower K M M' :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rw [ptTwGenusUpB_map hMM']; rfl)
  have hFM' : IsFunField K M' := isFunField_intermediateField hK hF M'
  obtain ⟨g', hg'⟩ := genus_intermediateField (K := K) hK hF M'
  have h1 := fdeg_le_fdeg_pow hK hFM' hg' (⟨y, hy⟩ : M') hl
  have h2 : (⟨y, hy⟩ : M') ^ l = algebraMap M M' ⟨y ^ l, hyl⟩ := by
    apply Subtype.ext
    rw [ptTwGenusUpB_map hMM']
    rfl
  rw [h2, fdeg_algebraMap_eq_finrank_mul_fdeg] at h1
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  haveI : Module.Finite M M' := Module.Finite.of_restrictScalars_finite F M M'
  rw [← Module.finrank_mul_finrank F M M']
  exact Nat.le_mul_of_pos_left _ Module.finrank_pos

end UltralimitFunctionField
end G
end PadicSections
