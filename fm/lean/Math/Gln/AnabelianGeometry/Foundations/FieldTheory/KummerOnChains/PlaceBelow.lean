import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PolynomialValuation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace KummerOrderDivisibility

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem tw_alg : Algebra.IsAlgebraic L (twT k L A l S) := by
  have := isGalois_proLTower k L A l S
  infer_instance

def below (W : towerPlace k L A l S) : HPlace k L :=
  ⟨W.1.comap (algebraMap L (twT k L A l S)), fun c => W.2.2 c, valuationSubring_comap_ne_top_of_isAlgebraic tw_alg W.1 W.2.1⟩

theorem below_eq (W : towerPlace k L A l S) : W.1.comap (algebraMap L (twT k L A l S)) = (below W).1 := rfl

theorem pow_dvd_order_of_kummer_generator_fixes (zr : ℕ → k) (hzr : twRoots k l zr) (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S)
    (hsi : twCan zr W si) (y : twT k L A l S) (hy : y ≠ 0) (hfy : si y = y) (t : L) (ht : IsUnif (below W) t)
    (b : ℕ) (m : ℤ) (hu : W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-m)) = 1) :
    ((l ^ b : ℕ) : ℤ) ∣ m := by
  have h := hsi.2 (below W) rfl t ht b m y hy hu
  rw [hfy, div_self hy] at h
  have hc : ∀ c : k, algebraMap L (twT k L A l S) (algebraMap k L c) ∈ W.1 := W.2.2
  rw [← map_zpow₀, ← map_zpow₀, ← map_one (algebraMap L (twT k L A l S)), ← map_sub, ← map_one (algebraMap k L), ← map_sub] at h
  by_contra hm
  have hne : (1 : k) - zr b ^ m ≠ 0 := by
    intro h0
    apply hm
    have := (hzr b).1
    rw [← this.zpow_eq_one_iff_dvd]
    exact (sub_eq_zero.1 h0).symm
  set x := algebraMap L (twT k L A l S) (algebraMap k L (1 - zr b ^ m)) with hx
  have hx0 : x ≠ 0 := by
    rw [hx, map_ne_zero_iff _ (algebraMap L _).injective, map_ne_zero_iff _ (algebraMap k L).injective]
    exact hne
  have hxi : x⁻¹ ∈ W.1 := by
    rw [hx, ← map_inv₀, ← map_inv₀]; exact hc _
  have h1 := (W.1.valuation_le_one_iff _).2 hxi
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h1
  exact absurd h (not_lt.2 h1)

end KummerOrderDivisibility
end G
end PadicSections
