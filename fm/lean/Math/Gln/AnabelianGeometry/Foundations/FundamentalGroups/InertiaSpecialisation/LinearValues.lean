import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.KummerCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRootOfUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement

noncomputable section

namespace PadicSections
namespace G
namespace LinearFactorPlaceValue

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters GenusZeroSpecialisation HR

variable {k : Type} [Field k]

theorem algebraMap_eq_cM {l n : ℕ} {a : Fin n → Option k} (c : k) : algebraMap k (MarkedLineTower l a) c = cM l a c := by
  apply Subtype.ext
  rw [cM_coe]
  rfl

theorem cM_inj {l n : ℕ} {a : Fin n → Option k} {c c' : k} (h : cM l a c = cM l a c') : c = c' := by
  have := congrArg Subtype.val h
  rw [cM_coe, cM_coe] at this
  exact (algebraMap k (AlgebraicClosure (RatFunc k))).injective this

theorem val_fin {l n : ℕ} {a : Fin n → Option k} [IsAlgClosed k]
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (z : MarkedLineTower l a) {c0 c : k}
    (h0 : W.1.valuation (z - cM l a c0) < 1) (hc : c ≠ c0) : W.1.valuation (z - cM l a c) = 1 := by
  have hne : c0 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have h1 : W.1.valuation (cM l a (c0 - c)) = 1 := CanonicalGeneratorKummerRoot.const_val W _ hne
  have h2 : z - cM l a c = (z - cM l a c0) + cM l a (c0 - c) := by
    simp only [cM, map_sub]
    ring
  rw [h2, Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact h0), h1]

theorem val_inf {l n : ℕ} {a : Fin n → Option k}
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (z : MarkedLineTower l a)
    (h0 : 1 < W.1.valuation z) (c : k) : W.1.valuation (z - cM l a c) = W.1.valuation z := by
  have h1 : W.1.valuation (cM l a c) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.2 c)
  exact Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h1 h0)

theorem fix_ratio {l n : ℕ} {a : Fin n → Option k} (σ : MarkedLineGaloisGroup l a) (z : MarkedLineTower l a) {c c1 : k}
    (hc : c ≠ c1) (hz : z - cM l a c1 ≠ 0)
    (h : σ ((z - cM l a c) / (z - cM l a c1)) = (z - cM l a c) / (z - cM l a c1)) : σ z = z := by
  have hz' : σ z - cM l a c1 ≠ 0 := by
    intro h0
    apply hz
    have : σ (z - cM l a c1) = 0 := by rw [map_sub, cM_fix]; exact h0
    exact (map_eq_zero_iff σ σ.injective).1 this
  rw [map_div₀, map_sub, map_sub, cM_fix, cM_fix, div_eq_div_iff hz' hz] at h
  have hcc : cM l a c - cM l a c1 ≠ 0 := by
    intro h0
    exact hc (cM_inj (sub_eq_zero.mp h0))
  have : (cM l a c - cM l a c1) * (σ z - z) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hcc
  · exact sub_eq_zero.mp h1

end LinearFactorPlaceValue
end G
end PadicSections
