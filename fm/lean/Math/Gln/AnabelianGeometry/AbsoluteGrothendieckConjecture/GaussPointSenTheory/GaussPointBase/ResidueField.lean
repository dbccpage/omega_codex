import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.ResidueField.MinimalPolynomial

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_completedMaxUnramified_norm_sub_lt_one (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) : ∃ b ∈ completedMaxUnramified p, ‖z - b‖ < 1 := by
  obtain ⟨y, hyA, hzy⟩ := completedMaxUnramified_dense z 1 one_pos
  have hy : IsIntegral (completedMaxUnramified p) y := hyA.isIntegral
  have hy1 : ‖y‖ ≤ 1 := by
    calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ max ‖y - z‖ ‖z‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (by rw [norm_sub_rev]; exact hzy.le) hz
  obtain ⟨hc, hv⟩ := minpoly_integral_and_norm_eval_eq_pow_natDegree y hy hy1
  obtain ⟨x, hx, -, hPx⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).K'_res (minpoly (completedMaxUnramified p) y)
    (minpoly.monic hy) (minpoly.natDegree_pos hy) hc
  rw [hv x hx] at hPx
  have hxy : ‖x - y‖ < 1 :=
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (minpoly.natDegree_pos hy).ne').1 hPx
  refine ⟨x, hx, ?_⟩
  calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ max ‖z - y‖ ‖y - x‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < 1 := max_lt hzy (by rwa [norm_sub_rev])

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
