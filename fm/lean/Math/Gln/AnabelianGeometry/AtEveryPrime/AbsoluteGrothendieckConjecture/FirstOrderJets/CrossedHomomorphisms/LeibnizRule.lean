import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CrossedHomomorphisms.LeibnizRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])} {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem leibniz_rule_of_difference_eq_sum_mul_atEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} (p2 : 2 ≤ p) (hT : IsSen p (ac p ρ) T)
    {ι : Type} [Fintype ι] {a g : ι → F → ℂ_[p]} {h1 h2 : F → ℂ_[p]}
    (ha : ∀ i, a i ∈ Fn p (ac p ρ)) (hg : ∀ i, g i ∈ Fn p (ac p ρ)) (hh1 : h1 ∈ Fn p (ac p ρ))
    (hh2 : h2 ∈ Fn p (ac p ρ)) (hid : ∀ y z, h1 (y * z) - h2 y = ∑ i, a i y * g i z) (y z : F) :
    T h1 (y * z) - T h2 y = ∑ i, (T (a i) y * g i z + a i y * T (g i) z) := by
  obtain ⟨T2, hT2⟩ := SenOperatorExistence.ext_main_atEveryPrime p p2 (F × F) (SenLeibnizRule.diagonalPairAction p ρ)
  obtain ⟨_, _, hder⟩ := Top.senFunctions_innerNilpotentAlgebraStep_holds_atEveryPrime p p2 (F × F) (SenLeibnizRule.diagonalPairAction p ρ) T2 hT2
  have nat : ∀ ι' : F × F → F, (∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z, ι' (SenLeibnizRule.diagonalPairAction p ρ σ z) = ac p ρ σ (ι' z)) →
      ∀ h ∈ Fn p (ac p ρ), h ∘ ι' ∈ Fn p (SenLeibnizRule.diagonalPairAction p ρ) ∧ T2 (h ∘ ι') = T h ∘ ι' :=
    fun ι' hι' h hh => FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p p2 F (F × F) (ac p ρ) (SenLeibnizRule.diagonalPairAction p ρ) T T2 ι' ⊤ isOpen_univ hι' hT hT2 h hh
  have nM := nat (fun z : F × F => z.1 * z.2) fun σ _ z => by
    simp only [SenLeibnizRule.diagonalPairAction, ac]; split_ifs <;> simp [map_mul]
  have n1 := nat Prod.fst fun _ _ _ => rfl
  have n2 := nat Prod.snd fun _ _ _ => rfl
  have hLR : (h1 ∘ fun z : F × F => z.1 * z.2) - h2 ∘ Prod.fst =
      ∑ i, (a i ∘ Prod.fst) * (g i ∘ Prod.snd) := by
    funext z
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply]
    exact hid z.1 z.2
  have key := congrArg T2 hLR
  rw [map_sub, map_sum, (nM _ hh1).2, (n1 _ hh2).2, Finset.sum_congr rfl fun i _ =>
    (hder _ (n1 _ (ha i)).1 _ (n2 _ (hg i)).1).trans (by rw [(n1 _ (ha i)).2, (n2 _ (hg i)).2])] at key
  simpa only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply, Pi.add_apply] using
    congrFun key (y, z)

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
