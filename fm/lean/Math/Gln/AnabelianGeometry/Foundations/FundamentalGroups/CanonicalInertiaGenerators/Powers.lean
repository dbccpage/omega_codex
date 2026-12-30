import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.ValuationComparison

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorPowers

open B ValuationSubringComparison

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {l : ℕ} {S : Set (HPlace k L)}

theorem stab_eq (W : towerPlace k L A l S) {σ : towerGaloisGroup₂ k L A l S} (hσ : σ ∈ twStab W)
    (y : twT k L A l S) : W.1.valuation (σ y) = 1 ↔ W.1.valuation y = 1 := by
  have e : W.1.comap (σ : twT k L A l S →+* twT k L A l S) = W.1 := by
    ext x
    rw [ValuationSubring.mem_comap]
    exact hσ x
  have := valuation_comap_eq_one_iff₆ W.1 (σ : twT k L A l S →+* twT k L A l S) y
  rw [e] at this
  exact this.symm

theorem pow_can (m : ℕ) (ze : k) (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S)
    (h : FrattiniFrame.IsCanonicalGeneratorAtLevel l m ze W si) (Q : ℕ) : FrattiniFrame.IsCanonicalGeneratorAtLevel l m (ze ^ Q) W (si ^ Q) := by
  refine ⟨pow_mem h.1 Q, ?_⟩
  intro V hV t ht m' y hy hv
  have hc : algebraMap L (twT k L A l S) (algebraMap k L ze) ^ m' ∈ W.1 := by
    rw [← map_zpow₀, ← map_zpow₀]; exact W.2.2 _
  have claim : ∀ j : ℕ, ∀ y : twT k L A l S, y ≠ 0 →
      W.1.valuation (y ^ (l ^ m) * algebraMap L _ t ^ (-m')) = 1 →
      W.1.valuation ((si ^ j) y / y - (algebraMap L (twT k L A l S) (algebraMap k L ze) ^ m') ^ j) < 1 := by
    intro j
    induction j with
    | zero =>
      intro y hy _
      rw [pow_zero, pow_zero, AlgEquiv.one_apply, div_self hy, sub_self, map_zero]
      exact zero_lt_one
    | succ j ih =>
      intro y hy hv
      have hsy : si y ≠ 0 := (map_ne_zero si).2 hy
      have hv' : W.1.valuation ((si y) ^ (l ^ m) * algebraMap L _ t ^ (-m')) = 1 := by
        have e : (si y) ^ (l ^ m) * algebraMap L (twT k L A l S) t ^ (-m') =
            si (y ^ (l ^ m) * algebraMap L _ t ^ (-m')) := by
          rw [map_mul, map_pow, map_zpow₀, AlgEquiv.commutes]
        rw [e, stab_eq W h.1]
        exact hv
      have e : (si ^ (j + 1)) y / y = ((si ^ j) (si y) / si y) * (si y / y) := by
        rw [pow_succ, AlgEquiv.mul_apply]
        field_simp
      rw [e, pow_succ]
      exact mul_near W.1 (ih _ hsy hv') (h.2 V hV t ht m' y hy hv) (pow_mem hc j) hc
  have hq : algebraMap L (twT k L A l S) (algebraMap k L (ze ^ Q)) ^ m' =
      (algebraMap L (twT k L A l S) (algebraMap k L ze) ^ m') ^ Q := by
    rw [map_pow, map_pow, ← zpow_natCast, ← zpow_natCast (_ ^ m'), ← zpow_mul, ← zpow_mul,
      mul_comm]
  rw [hq]
  exact claim Q y hy hv

end CanonicalGeneratorPowers
end G
end PadicSections
