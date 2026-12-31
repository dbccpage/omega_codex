import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.DifferenceAndNorm

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def co_lin {F : Type} (a : ℤ_[p]) (l : F → ℤ_[p]) (b : ℤ_[p]) (l' : F → ℤ_[p]) : F → ℤ_[p] :=
  fun y => a * l y + b * l' y

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem homKilling_linear_combination {W N : Subgroup F} {l l' : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) (hl' : IsContinuousHomKilling p W N l') (a b : ℤ_[p]) :
    IsContinuousHomKilling p W N (co_lin p a l b l') := by
  refine ⟨⟨(continuousOn_const.mul hl.1.1).add (continuousOn_const.mul hl'.1.1), fun y hy z hz => ?_⟩,
    fun y hy => ?_⟩
  · simp only [co_lin, hl.1.2 y hy z hz, hl'.1.2 y hy z hz]; ring
  · simp [co_lin, hl.2 y hy, hl'.2 y hy]

theorem homKilling_mono {W W' N : Subgroup F} {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) (h : W' ≤ W) : IsContinuousHomKilling p W' N l :=
  ⟨⟨hl.1.1.mono h, fun y hy z hz => hl.1.2 y (h hy) z (h hz)⟩, hl.2⟩

theorem conjugationNorm_linear_combination (x : F) (a : ℤ_[p]) (l : F → ℤ_[p]) (b : ℤ_[p]) (l' : F → ℤ_[p]) (y : F) :
    conjugationNorm p x (co_lin p a l b l') y = a * conjugationNorm p x l y + b * conjugationNorm p x l' y := by
  simp [conjugationNorm, co_lin, Finset.sum_add_distrib, Finset.mul_sum]

end

end
end AbsoluteGrothendieck.UniformWeights.Core
