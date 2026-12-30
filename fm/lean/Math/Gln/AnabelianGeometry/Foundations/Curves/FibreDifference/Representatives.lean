import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Representatives
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem torsionRepresentativesExist_holds : PadicSections.G.TorsionRepresentativesExist := by
  intro p l n k F _ _ _ hS
  obtain ⟨hk, hfb, hch, hp, -, hF, hl, hlp, ⟨a, rfl⟩, -⟩ := hS
  have := hk
  have := hch
  have hN : 1 ≤ l ^ a := Nat.one_le_pow _ _ hl.pos
  have hN0 : ((l ^ a : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    apply pow_ne_zero
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  have hfin : Finite (Pic0Tors k F (l ^ a)) :=
    hfb.2 (l ^ a) hN
  refine ⟨Pic0Tors k F (l ^ a), hfin,
    fun T => ((Quotient.out (T : PicardZero k F) : DegreeZeroDivisors k F) : HDiv k F), ?_, ?_⟩
  · intro T
    refine ⟨(Quotient.out (T : PicardZero k F)).2, ?_⟩
    have hT : (l ^ a) • (T : PicardZero k F) = 0 := T.2
    have he : (QuotientAddGroup.mk (Quotient.out (T : PicardZero k F)) : PicardZero k F) = T :=
      Quotient.out_eq _
    rw [← he, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at hT
    rw [natCast_zsmul]
    exact hT
  · intro D hD hnD
    let x : DegreeZeroDivisors k F := ⟨D, hD⟩
    have hx : (QuotientAddGroup.mk x : PicardZero k F) ∈ Pic0Tors k F (l ^ a) := by
      show (l ^ a) • (QuotientAddGroup.mk x : PicardZero k F) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul]
      rw [natCast_zsmul] at hnD
      exact hnD
    refine ⟨⟨_, hx⟩, ?_⟩
    have he : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x : PicardZero k F)) : PicardZero k F) =
        QuotientAddGroup.mk x := Quotient.out_eq _
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at he
    have h2 : D - ((Quotient.out (QuotientAddGroup.mk x : PicardZero k F) : DegreeZeroDivisors k F) : HDiv k F) =
        ((-(Quotient.out (QuotientAddGroup.mk x : PicardZero k F)) + x : DegreeZeroDivisors k F) : HDiv k F) := by
      simp [x, sub_eq_neg_add]
    show D - ((Quotient.out (QuotientAddGroup.mk x : PicardZero k F) : DegreeZeroDivisors k F) : HDiv k F) ∈ Prin k F
    rw [h2]
    exact he

end G
end PadicSections

end
