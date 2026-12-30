import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionCountDivisible
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionCardinality

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem genusComparison_holds : GenusBoundOfPicardInjection := by
  intro p l _ _ k _ _ hk hlp F' Z _ _ _ _ hF' hZ Q _ φ u hφ hu g' g hg' hg
  have hk' := hk
  have hl : l.Prime := Fact.out
  have hPZ := (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny) k Z p l (g : ℤ) hk Fact.out inferInstance hl hlp hZ hg
  obtain ⟨hA, -⟩ := pCt p l k F' hk hlp hF' g' hg'
  obtain ⟨hB, -⟩ := pCt p l k Z hk hlp hZ g hg
  have hAfin : Finite {x : B.Pic k F' // l • x = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hl.ne_zero)
  let e : {x : B.Pic k F' // l • x = 0} → AddCommGroup.primaryComponent (B.Pic k F') l :=
    fun a => ⟨a.1, AddCommGroup.mem_primaryComponent.2 ⟨1, by simpa using a.2⟩⟩
  choose z hzmem hz using fun a => hu (e a)
  choose m hm using fun a => AddCommGroup.mem_primaryComponent.1 (hzmem a)
  have _ := Fintype.ofFinite {x : B.Pic k F' // l • x = 0}
  set M := Finset.univ.sup m + 1 with hMdef
  have hzM : ∀ a, l ^ M • z a = 0 := by
    intro a
    have h0 : m a ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ a)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (h0.trans (Nat.le_succ _))
    rw [show M = m a + c from hc, pow_add, mul_nsmul, hm a, nsmul_zero]
  set T := (TorsionCardQuotient.mulN (B.Pic k Z) (l ^ M)).ker with hTdef
  have hTfin : Finite T := by
    have hc := TorsionCardDivisibility.card_tors (k := k) (F := Z) hZ (l ^ M) (pow_ne_zero _ hl.ne_zero)
    have h5 : Finite (B.Pic0Tors k Z (l ^ M)) :=
      hPZ.1.2 _ (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl.ne_zero))
    have h0 : Nat.card {x : B.Pic k Z // l ^ M • x = 0} ≠ 0 := by rw [hc]; exact Nat.card_pos.ne'
    have h6 := Nat.finite_of_card_ne_zero h0
    exact Finite.of_equiv {x : B.Pic k Z // l ^ M • x = 0} (Equiv.subtypeEquivRight (fun x => Iff.rfl))
  set w := (u.comp T.subtype).rangeRestrict with hwdef
  have hw : Function.Surjective w := AddMonoidHom.rangeRestrict_surjective _
  have hRfin : Finite (u.comp T.subtype).range := Finite.of_surjective w hw
  have h1 := @TorsionCardQuotient.card_tors_le_of_surj _ _ _ _ hTfin w hw l
  have h2 : Nat.card {x : T // l • x = 0} = Nat.card {x : B.Pic k Z // l • x = 0} := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, by simpa using congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨y.1, show l ^ M • y.1 = 0 by
          rw [hMdef, pow_succ', mul_nsmul, y.2, nsmul_zero]⟩, Subtype.ext (by simpa using y.2)⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  have h3 : Nat.card {x : B.Pic k F' // l • x = 0} ≤
      Nat.card {x : (u.comp T.subtype).range // l • x = 0} := by
    refine Nat.card_le_card_of_injective
      (fun a => ⟨⟨φ (e a), AddMonoidHom.mem_range.2 ⟨⟨z a, hzM a⟩, hz a⟩⟩, ?_⟩) ?_
    · apply Subtype.ext
      change l • φ (e a) = 0
      rw [← map_nsmul, show l • e a = 0 from Subtype.ext a.2, map_zero]
    · intro a b hab
      have h7 : φ (e a) = φ (e b) := congrArg (fun x => (x.1 : Q)) hab
      have h10 : (e a).1 = (e b).1 := congrArg Subtype.val (hφ h7)
      exact Subtype.ext h10
  have h8 : l ^ (2 * g') ≤ l ^ (2 * g) := by
    rw [← hA, ← hB, ← h2]; exact h3.trans h1
  have h9 := (Nat.pow_le_pow_iff_right hl.one_lt).1 h8
  omega

end PadicSections.G.Mv
