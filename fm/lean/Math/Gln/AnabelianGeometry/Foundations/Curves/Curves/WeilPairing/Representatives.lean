import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.LevelCompatibility

universe u

namespace PadicSections
namespace K

open B V

section E

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem ClPairE_spec {N : ℕ} (hwd : WeilPairingWellDefined k F N) {x y : PicardZero k F} {z : k}
    (h : ClPair_Rep N x y z) : ClPair_e N x y = z := by
  have hex : ∃ z : k, ClPair_Rep N x y z := ⟨z, h⟩
  unfold ClPair_e
  rw [dif_pos hex]
  exact hwd x y _ _ hex.choose_spec h

theorem ClPairE_tors {N : ℕ} {x : PicardZero k F} (hx : N • x = 0) :
    ∃ (D : DegreeZeroDivisors k F) (f : F), f ≠ 0 ∧ IsDivOf k F f (N • (D : HDiv k F)) ∧ DegreeZeroClass D = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨f, hf, hfD⟩ := exists_isDivOf_nsmul_of_torsion (D := D) (n := N) hx
  exact ⟨D, f, hf, hfD, rfl⟩

theorem ClPairE_move [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hD1 : ∀ V : HPlace k F, V.deg = 1) {N : ℕ} {y : PicardZero k F}
    (hy : N • y = 0) (S : Finset (HPlace k F)) :
    ∃ (D' : DegreeZeroDivisors k F) (f' : F), f' ≠ 0 ∧ IsDivOf k F f' (N • (D' : HDiv k F)) ∧
      DegreeZeroClass D' = y ∧ Disjoint S (D' : HDiv k F).support := by
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨h, E, hh, hE, hS⟩ := hMove k F hF (D0 : HDiv k F) S
  have hE0 : E ∈ DegreeZeroDivisors k F := by
    rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
    exact CPLev_degreePrincipal hF hWR hD1 hh hE
  let D' : DegreeZeroDivisors k F := D0 + ⟨E, hE0⟩
  have hz : ((⟨E, hE0⟩ : DegreeZeroDivisors k F) : PicardZero k F) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact ⟨h, hh, hE⟩)
  have hcl : (D' : PicardZero k F) = (D0 : PicardZero k F) := by
    rw [QuotientAddGroup.mk_add, hz, add_zero]
  have hy' : N • (D' : PicardZero k F) = 0 := by rw [hcl]; exact hy
  obtain ⟨f', hf', hf'D⟩ := exists_isDivOf_nsmul_of_torsion (D := D') (n := N) hy'
  refine ⟨D', f', hf', hf'D, hcl, ?_⟩
  rw [Finset.disjoint_left]
  intro V hV hV'
  rw [Finsupp.mem_support_iff] at hV'
  apply hV'
  have := hS V hV
  simpa [D'] using this

theorem ClPairE_isPair {N : ℕ} (hwd : WeilPairingWellDefined k F N) :
    IsWeilPairingOfLevel N (ClPair_e (k := k) (F := F) N) := by
  intro D D' f f' a b hf hf' hfD hf'D hdis ha hb
  rw [eq_valueProdOnDivisor_of_evalOnDivisor ha, eq_valueProdOnDivisor_of_evalOnDivisor hb]
  exact ClPairE_spec hwd ⟨D, D', f, f', hf, hf', hfD, hf'D, hdis, rfl, rfl, rfl⟩

end E

end K
end PadicSections
