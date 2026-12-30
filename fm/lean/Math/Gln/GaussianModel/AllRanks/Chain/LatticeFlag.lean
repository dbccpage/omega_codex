import Gln.GaussianModel.AllRanks.Chain.Defs
import Gln.GaussianModel.AllRanks.Chain.Blocks.LatticeFlag

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

theorem exists_flag {n : ℕ} (z : n ≠ 0) (g : GL (Fin n) 𝔸) {w : (Fin n → ℚ) → ℝ} (pos : ∀ t ≠ 0, 0 < w t) (smul : ∀ k : ℚ, k ≠ 0 → ∀ t ≠ 0, w (k • t) = w t)
    (add : ∀ t ≠ 0, ∀ t' ≠ 0, t + t' ≠ 0 → min (w t) (w t') ≤ w (t + t')) :
    ∃ c : Chain n, c.z = 0 ∧ c.InTube ∧ ∀ φ : Exponent n, c.val φ = ∑' t, w t * φ.val (g.1 *ᵥ rat t) :=
  (Blocks.exists_flag g z pos smul add).imp fun c h => ⟨h.1, (c.inTube_iff (.sym 1)).2 (h.2.1 _), h.2.2⟩

end Grand.Chain
