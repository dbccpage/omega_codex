import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.CosetStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.LinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.BidegreeInduction
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis AbsoluteGrothendieck.SenOperatorOnFunctions.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fallingFactorial_two {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T : Module.End K N) (f : N) :
    PP T 2 f = T (T f) - T f := by
  rw [fallingFactorial_succ, fallingFactorial_succ]; simp [PP]

theorem eq_apply_one_of_mem_bidegreeProductSpan {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (V : Subgroup F) (h : V → ℂ_[p]) (hh : h ∈ BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow 1 1)) : ∀ v, h v = h 1 := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨d, hd, l0, l1, h0, h1, -, -, rfl⟩ := hm
    have hd1 : d.1 + d.2 < 1 := hd.1
    have e0 : l0 = [] := List.length_eq_zero_iff.mp (by omega)
    have e1 : l1 = [] := List.length_eq_zero_iff.mp (by omega)
    subst e0 e1
    intro v; simp
  | zero => intro v; simp
  | add a b _ _ ha hb => intro v; simp [ha v, hb v]
  | smul c a _ ha => intro v; simp [ha v]

theorem zero_mem_SS {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (V : Subgroup F) (D : Set (ℕ × ℕ)) : (0 : F → ℂ_[p]) ∈ BidegreeFunctionals p ρ V D := by
  refine ⟨continuous_const, rfl, fun y => ?_⟩
  have e : dy p V (0 : F → ℂ_[p]) y = 0 := by funext v; simp [dy]
  rw [e]; exact zero_mem _

theorem tgt_add {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (V : Subgroup F) (f : F → ℂ_[p]) (hf : f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1)) : ∀ v ∈ V, ∀ y, f (v * y) = f v + f y := by
  intro v hv y
  have h := eq_apply_one_of_mem_bidegreeProductSpan p ρ V _ (hf.2.2 y) ⟨v, hv⟩
  simp only [dy, OneMemClass.coe_one, one_mul, hf.2.1, sub_zero] at h
  linear_combination h

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
