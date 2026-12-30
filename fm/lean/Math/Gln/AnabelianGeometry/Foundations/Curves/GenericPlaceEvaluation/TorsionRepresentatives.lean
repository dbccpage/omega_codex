import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G
namespace TorsionClassRepresentatives

open PadicSections.B PadicSections.V

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

theorem rep (hL : IsFunField k K) (n : ℕ) (P0 : HPlace k K) (x : Pic0Tors k K n) :
    ∃ D : DegreeZeroDivisors k K, DegreeZeroClass D = (x : PicardZero k K) ∧ (D : HDiv k K) P0 = 0 ∧
      ∃ t : K, t ≠ 0 ∧ IsDivOf k K t (n • (D : HDiv k K)) := by
  classical
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (x : PicardZero k K)
  obtain ⟨h, Em, hh0, hhE, hoff⟩ := PadicSections.K.moving_lemma_curve k K hL (D : HDiv k K) {P0}
  have hEmP : Em ∈ Prin k K := ⟨h, hh0, hhE⟩
  have hEm0 : Em ∈ DegreeZeroDivisors k K := PadicSections.K.deg_principal_eq_zero k K hL Em hEmP
  let D' : DegreeZeroDivisors k K := ⟨(D : HDiv k K) + Em, add_mem D.2 hEm0⟩
  have hcl : DegreeZeroClass D' = (x : PicardZero k K) := by
    rw [← hD]
    show (QuotientAddGroup.mk D' : PicardZero k K) = QuotientAddGroup.mk D
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have e : ((-D' + D : DegreeZeroDivisors k K) : HDiv k K) = -Em := by
      show -((D : HDiv k K) + Em) + D = -Em
      abel
    rw [e]
    exact neg_mem hEmP
  refine ⟨D', hcl, hoff P0 (Finset.mem_singleton_self _), ?_⟩
  have hx : n • (x : PicardZero k K) = 0 := x.2
  have h2 : (QuotientAddGroup.mk (n • D') : PicardZero k K) = 0 := by
    rw [QuotientAddGroup.mk_nsmul]
    change n • DegreeZeroClass D' = 0
    rw [hcl, hx]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
  obtain ⟨t, ht0, ht⟩ := h2
  exact ⟨t, ht0, by simpa using ht⟩

theorem exists_torsion_divisor_representatives (hL : IsFunField k K) (n : ℕ) (P0 : HPlace k K) :
    ∃ (Tl : Pic0Tors k K n → DegreeZeroDivisors k K) (tl : Pic0Tors k K n → K),
      (∀ x, DegreeZeroClass (Tl x) = (x : PicardZero k K) ∧ (Tl x : HDiv k K) P0 = 0 ∧ tl x ≠ 0 ∧
        IsDivOf k K (tl x) (n • (Tl x : HDiv k K))) ∧ Tl 0 = 0 ∧ tl 0 = 1 := by
  classical
  choose D hD1 hD2 t ht0 ht using rep hL n P0
  refine ⟨fun x => if x = 0 then 0 else D x, fun x => if x = 0 then 1 else t x,
    fun x => ?_, by simp, by simp⟩
  by_cases hx : x = 0
  · subst hx
    simp only [if_true]
    refine ⟨?_, rfl, one_ne_zero, ?_⟩
    · rfl
    · intro V u _
      simp
  · simp only [hx, if_false]
    exact ⟨hD1 x, hD2 x, ht0 x, ht x⟩

end TorsionClassRepresentatives
end G
end PadicSections
