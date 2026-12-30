import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.DiagonalAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem senOperator_difference_eq_sum_atEveryPrime (hEXT : SenOperatorOnFunctionsExistsAtEveryPrime p) (hALG : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hsenEquivariant : SenOperatorEquivarianceAtEveryPrime p) (p2 : 2 ≤ p)
    (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T)
    {ι : Type} (S : Finset ι) (E g : ι → F → ℂ_[p]) (e0 f : F → ℂ_[p]) (k : ι → ℂ_[p])
    (hf : f ∈ Fn p (ac p ρ)) (hE : ∀ s, E s ∈ Fn p (ac p ρ)) (hg : ∀ s, g s ∈ Fn p (ac p ρ))
    (he0 : e0 ∈ Fn p (ac p ρ)) (hTe0 : T e0 = 0) (hTE : ∀ s, T (E s) = k s • E s)
    (hid : ∀ u y, f (u * y) * e0 u - f u * e0 u = ∑ s ∈ S, E s u * g s y) (u y : F) :
    T f (u * y) * e0 u - T f u * e0 u = ∑ s ∈ S, E s u * (T (g s) y + k s * g s y) := by
  obtain ⟨T2, hT2⟩ := hEXT p2 (F × F) (diagonalPairAction p ρ)
  obtain ⟨_, _, hder⟩ := hALG p2 (F × F) (diagonalPairAction p ρ) T2 hT2
  have nat : ∀ ι' : F × F → F, (∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z, ι' (diagonalPairAction p ρ σ z) = ac p ρ σ (ι' z)) →
      ∀ h ∈ Fn p (ac p ρ), h ∘ ι' ∈ Fn p (diagonalPairAction p ρ) ∧ T2 (h ∘ ι') = T h ∘ ι' :=
    fun ι' hι' h hh => hsenEquivariant p2 F (F × F) (ac p ρ) (diagonalPairAction p ρ) T T2 ι' ⊤ isOpen_univ hι' hT hT2 h hh
  have hM : ∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z : F × F,
      (fun z : F × F => z.1 * z.2) (diagonalPairAction p ρ σ z) = ac p ρ σ ((fun z : F × F => z.1 * z.2) z) := by
    intro σ _ z; simp only [diagonalPairAction, ac]; split_ifs <;> simp [map_mul]
  have h1 : ∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z : F × F,
      (Prod.fst : F × F → F) (diagonalPairAction p ρ σ z) = ac p ρ σ z.1 := fun _ _ _ => rfl
  have h2 : ∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z : F × F,
      (Prod.snd : F × F → F) (diagonalPairAction p ρ σ z) = ac p ρ σ z.2 := fun _ _ _ => rfl
  obtain ⟨fM, TfM⟩ := nat (fun z : F × F => z.1 * z.2) hM f hf
  obtain ⟨f1, Tf1⟩ := nat Prod.fst h1 f hf
  obtain ⟨e1, Te1⟩ := nat Prod.fst h1 e0 he0
  have hLR : (f ∘ fun z : F × F => z.1 * z.2) * (e0 ∘ Prod.fst) - (f ∘ Prod.fst) * (e0 ∘ Prod.fst) =
      ∑ s ∈ S, (E s ∘ Prod.fst) * (g s ∘ Prod.snd) := by
    funext z; simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply]; exact hid z.1 z.2
  have hL : T2 ((f ∘ fun z : F × F => z.1 * z.2) * (e0 ∘ Prod.fst) - (f ∘ Prod.fst) * (e0 ∘ Prod.fst)) =
      (T f ∘ fun z : F × F => z.1 * z.2) * (e0 ∘ Prod.fst) - (T f ∘ Prod.fst) * (e0 ∘ Prod.fst) := by
    rw [map_sub, hder _ fM _ e1, hder _ f1 _ e1, TfM, Tf1, Te1, hTe0]
    funext z; simp
  have hR : T2 (∑ s ∈ S, (E s ∘ Prod.fst) * (g s ∘ Prod.snd)) =
      ∑ s ∈ S, ((T (E s) ∘ Prod.fst) * (g s ∘ Prod.snd) + (E s ∘ Prod.fst) * (T (g s) ∘ Prod.snd)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hder _ (nat Prod.fst h1 _ (hE s)).1 _ (nat Prod.snd h2 _ (hg s)).1, (nat Prod.fst h1 _ (hE s)).2, (nat Prod.snd h2 _ (hg s)).2]
  have key := congrFun (hL.symm.trans ((congrArg T2 hLR).trans hR)) (u, y)
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply, Pi.add_apply, hTE,
    Pi.smul_apply, smul_eq_mul] at key
  rw [key]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
