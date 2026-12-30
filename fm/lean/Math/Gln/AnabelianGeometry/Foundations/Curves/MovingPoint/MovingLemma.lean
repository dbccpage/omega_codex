import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.MovingLemmaForDivisors
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

open Classical in
private theorem SaVMoveA_split {k F : Type} [Field k] [Field F] [Algebra k F] (D : HDiv k F) :
    D = ((D.support.val.bind fun V => Multiset.replicate (D V).toNat V).map
          fun w => Finsupp.single w (1 : ℤ)).sum -
      ((D.support.val.bind fun V => Multiset.replicate (-D V).toNat V).map
          fun w => Finsupp.single w (1 : ℤ)).sum := by
  have key : ∀ a : HPlace k F → ℕ,
      ((D.support.val.bind fun V => Multiset.replicate (a V) V).map
          fun w => Finsupp.single w (1 : ℤ)).sum =
        ∑ V ∈ D.support, Finsupp.single V ((a V : ℕ) : ℤ) := by
    intro a
    rw [Multiset.map_bind, Multiset.sum_bind]
    rw [← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Multiset.map_replicate, Multiset.sum_replicate, Finsupp.smul_single, nsmul_eq_mul,
      mul_one]
  rw [key, key]
  ext W
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  by_cases hW : W ∈ D.support
  · simp only [hW, if_true]; omega
  · simp only [hW, if_false]; simpa using hW

theorem SaVMoveA_holds : DegreeZeroMovingLemma := by
  classical
  intro k F _ _ _ p l n hs S de _
  obtain ⟨hk, -, -, -, -, hF, -⟩ := hs
  obtain ⟨h, E, hh, hE, hS⟩ := PadicSections.K.moving_lemma_curve k F hF de S
  have hsp := SaVMoveA_split (de + E)
  refine ⟨(de + E).support.val.bind fun V => Multiset.replicate ((de + E) V).toNat V,
    (de + E).support.val.bind fun V => Multiset.replicate (-(de + E) V).toNat V, ?_, ?_, ?_⟩
  · intro w hw hwS
    obtain ⟨V, hV, hwV⟩ := Multiset.mem_bind.1 hw
    rw [Multiset.eq_of_mem_replicate hwV] at hwS
    exact (Finsupp.mem_support_iff.1 (Finset.mem_def.2 hV)) (hS V hwS)
  · intro w hw hwS
    obtain ⟨V, hV, hwV⟩ := Multiset.mem_bind.1 hw
    rw [Multiset.eq_of_mem_replicate hwV] at hwS
    exact (Finsupp.mem_support_iff.1 (Finset.mem_def.2 hV)) (hS V hwS)
  · rw [← hsp]
    have : de - (de + E) = -E := by abel
    rw [this]
    exact (Prin k F).neg_mem ⟨h, hh, hE⟩

end G
end PadicSections

end
