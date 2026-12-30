import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.CrossRatio
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsInTower
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace TowerKummerRoots

open B

private theorem zpow_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (ha : a < 1)
    (n : ℤ) (h : a ^ n = 1) : n = 0 := by
  rcases n with m | m
  · rcases m with _ | m
    · rfl
    · exfalso
      rw [Int.ofNat_eq_natCast, zpow_natCast] at h
      exact (Right.pow_lt_one_of_lt (Nat.succ_pos m) ha).ne h
  · exfalso
    rw [zpow_negSucc] at h
    by_cases h0 : a = 0
    · rw [h0, zero_pow (Nat.succ_ne_zero m), inv_zero] at h; exact zero_ne_one h
    · have hp := Right.pow_lt_one_of_lt (Nat.succ_pos m) ha
      have h1 := (one_lt_inv₀ (zero_lt_iff.2 (pow_ne_zero (m + 1) h0))).2 hp
      rw [h] at h1
      exact lt_irrefl _ h1

theorem valuation_X_sub_eq_one_of_not_mem {k' : Type} [Field k'] {n : ℕ} (a : Fin n → Option k') (hP : HR.PtNorm a)
    (hn : 3 ≤ n) (i : Fin n) (ai : k') (hai : a i = some ai) (V : HPlace k' (RatFunc k'))
    (hV : V ∉ HR.ptS a) :
    V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') ai) = 1 := by
  have h1 : ¬ HR.OverPt (a i) V := fun h => hV ⟨i, h⟩
  have h2 : ¬ HR.OverPt (a ⟨2, by omega⟩) V := fun h => hV ⟨_, h⟩
  rw [hai] at h1
  rw [(hP.2 ⟨2, by omega⟩).2.2 rfl] at h2
  simp only [HR.OverPt, not_lt] at h1 h2
  have hc : V.1.valuation (algebraMap k' (RatFunc k') ai) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 ai)
  refine le_antisymm ?_ h1
  exact (Valuation.map_sub _ _ _).trans (max_le h2 hc)

theorem kummerRootsInTower_holds : GenusZeroUniqueness.PrimePowerKummerRootsInTower := by
  intro k' _ _ l n hl hl0 a hP hn i ai hai c₀
  have hF : IsFunField k' (RatFunc k') := RatFuncLinearPrimes.isFunField
  have hf0 : (RatFunc.X - algebraMap k' (RatFunc k') ai : RatFunc k') ≠ 0 :=
    sub_ne_zero.2 fun h => RatFunc.transcendental_X (by rw [h]; exact isAlgebraic_algebraMap ai)
  have hb := PadicSections.V.CBaseT_base k' (RatFunc k') hF
  obtain ⟨D, hD⟩ := hb.2.2.1 _ hf0
  have hU : Units.mk0 _ hf0 ∈ twUSet k' (RatFunc k') (HR.ptS a) (l ^ c₀) := by
    refine ⟨D, hD, fun V hV => ?_⟩
    obtain ⟨u, hu⟩ := hb.2.1 V
    have h := hD V u hu
    rw [valuation_X_sub_eq_one_of_not_mem a hP hn i ai hai V hV] at h
    rw [zpow_eq_one _ hu.1 _ h.symm]
    exact dvd_zero _
  obtain ⟨y0, hy0, hy⟩ := exists_root_mem_tower_of_mem_kummerUnits (A := AlgebraicClosure (RatFunc k')) ‹IsAlgClosed k'›
    inferInstance hF (HR.ptS a) hl hl0 c₀ _ hU
  refine ⟨⟨y0, hy0⟩, Subtype.ext ?_⟩
  change y0 ^ (l ^ c₀) = _
  rw [hy]
  simp [HR.tM, HR.cM]

end TowerKummerRoots
end G
end PadicSections
