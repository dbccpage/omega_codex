import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.CommutatorDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.DiagonalAction

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {H0 : Subgroup (padicInertiaSubgroup p)}

theorem tw_prod_atEveryPrime (hEXT : SenOperatorOnFunctionsExistsAtEveryPrime p) (hALG : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hsenEquivariant : SenOperatorEquivarianceAtEveryPrime p) (p2 : 2 ≤ p)
    (ρ : H0 →* MulAut G) (T : Module.End ℂ_[p] (G → ℂ_[p])) (hT : IsSen p (ac p ρ) T)
    (l m f : G → ℂ_[p]) (h : tw_Hs l m f) (hl : l ∈ Fn p (ac p ρ)) (hm : m ∈ Fn p (ac p ρ))
    (hf : f ∈ Fn p (ac p ρ)) (h1 : (fun _ : G => (1 : ℂ_[p])) ∈ Fn p (ac p ρ))
    (hT1 : T (fun _ : G => (1 : ℂ_[p])) = 0) (hTl : T l = l) (hTm : T m = m) (x y : G) :
    T f (x * y * x⁻¹ * y⁻¹) = 2 * f (x * y * x⁻¹ * y⁻¹) := by
  have key : ∀ u v : G, T f (u * v) - 2 * f (u * v) = (T f u - 2 * f u) + (T f v - 2 * f v) := by
    intro u v
    have e := SenLeibnizRule.senOperator_difference_eq_sum_atEveryPrime p ρ hEXT hALG hsenEquivariant p2 T hT (Finset.univ : Finset Bool)
      (fun s : Bool => cond s l (fun _ : G => (1 : ℂ_[p]))) (fun s : Bool => cond s m f)
      (fun _ : G => (1 : ℂ_[p])) f (fun s : Bool => cond s (1 : ℂ_[p]) 0) hf
      (fun s => by cases s; exacts [h1, hl]) (fun s => by cases s; exacts [hf, hm]) h1 hT1
      (fun s => by
        cases s
        · show T (fun _ : G => (1 : ℂ_[p])) = (0 : ℂ_[p]) • (fun _ : G => (1 : ℂ_[p]))
          rw [hT1, zero_smul]
        · show T l = (1 : ℂ_[p]) • l
          rw [hTl, one_smul])
      (fun a b => by
        simp only [Fintype.sum_bool, cond_true, cond_false]
        rw [h.2.2]; ring) u v
    simp only [Fintype.sum_bool, cond_true, cond_false, hTm] at e
    rw [h.2.2]
    linear_combination e
  have e := tw_add_comm (l := fun u : G => T f u - 2 * f u) key x y
  exact sub_eq_zero.1 e

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
