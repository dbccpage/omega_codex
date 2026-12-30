import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.Probability.Independent
import Gln.ForMathlib.Probability.SampleSpace
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Continuity
import Gln.ForMathlib.ValuedLattice.RealFiltration.LimitLattice
import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.LatticePairing

open MetricLattice CompleteMetricLattice Discrete RealFiltration EuclideanCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone.BusemannPairing

open IsSortingLattice

section

variable {X : Type*} [CatZeroCone X] {ν : ℝ} (P : BusemannPairing X ν)

theorem pair_sub_pair_self_le (x y : X) :
    P.pair x y - P.pair y y ≤ ν / 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  have young : P.pair x y ≤ ν * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) := sub_nonneg.1 (P.defect_nonneg x y)
  linarith [inner_self y ▸ P.inner_le y y]

variable [Lattice X] [IsSortingLattice X] {x y w z z' : X}

variable (w z) in
theorem sub_sub_inf_le_excess :
    P.pair w z - P.pair w (w ⊓ z) - (P.pair (w ⊓ z) z - P.pair (w ⊓ z) (w ⊓ z)) ≤ P.excess w z := by
  set m := w ⊓ z
  have right : dist m w ^ 2 + dist m z ^ 2 ≤ dist w z ^ 2 := by
    have side : dist m z ≤ dist w (w ⊔ z) := by simpa using dist_inf_le w (w ⊔ z) z z
    grw [side, dist_sq_add_dist_sq_le inf_le_left le_sup_left, IsSortingLattice.dist_inf_sup]
  have angle : ⟪w, z⟫ + ‖m‖ ^ 2 ≤ ⟪w, m⟫ + ⟪m, z⟫ := by
    simp only [dist_sq_eq, inner_comm m w] at right
    linarith
  have self : P.pair m m ≤ ν * ‖m‖ ^ 2 := by simpa [defect] using P.defect_nonneg m m
  unfold excess
  linarith [P.inner_le w m, P.inner_le m z, mul_le_mul_of_nonneg_left angle P.weight_nonneg]

theorem pair_sup_sub_pair_le (mono : ∀ {z z'}, z ≤ z' → Monotone fun y => P.pair y z' - P.pair y z)
    (le : x ≤ z') (sup_le : x ⊔ y ≤ w) (inf_le : w ⊓ z ≤ y) :
    P.pair (x ⊔ y) z - P.pair y z ≤ P.pair x z' - P.pair (x ⊓ y) z' + P.excess w z := by
  let m := w ⊓ z
  have lowered : P.pair (x ⊔ y) z - P.pair (x ⊔ y) m - (P.pair y z - P.pair y m) ≤ P.excess w z :=
    (sub_le_sub (mono inf_le_right sup_le) (mono inf_le_right inf_le)).trans
      (P.sub_sub_inf_le_excess w z)
  have norms : ‖x ⊓ y‖ ^ 2 + ‖x ⊔ y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa [norm_def] using sort x 0 y 0
  have compared := calc P.pair (x ⊔ y) m - P.pair y m
    _ ≤ P.pair (x ⊔ y) y - P.pair y y := by linarith [mono inf_le (le_sup_right : y ≤ x ⊔ y)]
    _ ≤ ν / 2 * (‖x ⊔ y‖ ^ 2 - ‖y‖ ^ 2) := P.pair_sub_pair_self_le ..
    _ ≤ ν / 2 * (‖x‖ ^ 2 - ‖x ⊓ y‖ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left norms P.weight_nonneg]
    _ ≤ P.pair x x - P.pair (x ⊓ y) x := by linarith [P.pair_sub_pair_self_le (x ⊓ y) x]
    _ ≤ P.pair x z' - P.pair (x ⊓ y) z' := by linarith [mono le (inf_le_left : x ⊓ y ≤ x)]
  linarith only [lowered, compared]

end

open Ultralimit in
theorem mul_relMean_le_submodularGap {I L : Type*} {𝒰 : Ultrafilter I} [CompleteMetricLattice L]
    {ν c c' : ℝ} (b : BusemannPairing (Ultralimit 𝒰 fun _ => RealFiltration L) ν)
    (mono : ∀ {z z'}, z ≤ z' → Monotone fun y => b.pair y z' - b.pair y z)
    (shift : ∀ y z a, b.pair y (z.translate a) = b.pair y z + a * (ν * y.mean))
    {ξ η ω ζ ζ'} (le : ξ ≤ ζ'.translate c) (sup_le : ξ ⊔ η ≤ ω) (inf_le : ω ⊓ ζ.translate c' ≤ η) :
    (c' - c) * ν * ξ.relMean η ≤ submodularGap (b.pair · ζ) ξ η + b.excess ω ζ +
      dist ξ (ξ ⊓ η) * √(ν * (2 * b.defect ζ' ζ)) := by
  have quotients := b.pair_sup_sub_pair_le mono le sup_le inf_le
  simp only [excess, shift, Ultralimit.inner_translate] at quotients
  unfold submodularGap excess relMean
  linear_combination quotients - c' * ν * ξ.mean_sup_add_mean_inf η +
    b.sub_sub_le_sqrt ξ (ξ ⊓ η) ζ' ζ

end EuclideanCone.BusemannPairing
