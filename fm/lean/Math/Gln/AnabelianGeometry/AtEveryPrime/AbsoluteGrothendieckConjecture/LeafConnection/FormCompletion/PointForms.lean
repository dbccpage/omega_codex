import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.PointForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_eqv_atEveryPrime (M : DatAtEveryPrime p) {g m : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])
    (w : Fin m → ℤ) (H : Subgroup (padicInertiaSubgroup p)) (hcw : ∀ k, ex_Wt M.act H 1 (c k))
    (hbw : ∀ i, ex_Wt M.act H (w i) (b i)) (Y : Gal G H) (σ : Y.Γ) (i : Fin (m + 1)) (a : Fin M.h → ℤ_[p]) :
    M.bt G c b i (acZ p M.act (Y.res σ) a) =
      Y.ch σ ((Fin.cons 1 w : Fin (m + 1) → ℤ) i) * σ • M.bt G c b i a := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [pointForm_zero_atEveryPrime, Fin.cons_zero, Finset.smul_sum, Finset.mul_sum, smul_mul', Y.θ_fix, Y.galoisEmbeddingEquivariant, Gal.ch]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcw k _ (Y.res_mem σ), map_mul, map_zpow₀, mul_left_comm]
  · simp only [pointForm_succ_atEveryPrime, Fin.cons_succ, Y.galoisEmbeddingEquivariant, Gal.ch]
    rw [hbw i _ (Y.res_mem σ), map_mul, map_zpow₀]

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
