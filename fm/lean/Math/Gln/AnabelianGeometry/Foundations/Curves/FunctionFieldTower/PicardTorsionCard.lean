import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

namespace PicZeroTorsionComparison

variable {k F : Type} [Field k] [Field F] [Algebra k F] (hG : AlgClosedFunctionFieldProperties k (F := F)) (n : ℕ)

theorem tDiv_top (E : HDiv k F) : tDiv k E ⊤ = 0 := by
  unfold tDiv
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨W, hW⟩
  exact W.2.2 hW

include hG in
theorem lift_ex (D : TorsionDegreeZeroDivisor F n) : ∃ E : HDiv k F, tDiv k E = D.1 := hG.surj D.1 D.2.1

def lft (D : TorsionDegreeZeroDivisor F n) : HDiv k F := (lift_ex hG n D).choose

theorem tDiv_lft_eq_val (D : TorsionDegreeZeroDivisor F n) : tDiv k (lft hG n D) = D.1 := (lift_ex hG n D).choose_spec

theorem lft_mem_div0 (D : TorsionDegreeZeroDivisor F n) : lft hG n D ∈ DegreeZeroDivisors k F := by
  show degHom k F _ = 0
  show HDiv.deg _ = 0
  rw [← hG.deg, tDiv_lft_eq_val]
  exact D.2.2.1

def cls (D : TorsionDegreeZeroDivisor F n) : PicardZero k F :=
  QuotientAddGroup.mk (⟨lft hG n D, lft_mem_div0 hG n D⟩ : DegreeZeroDivisors k F)

include hG in
theorem mk_eq_iff (a b : DegreeZeroDivisors k F) :
    (QuotientAddGroup.mk a : PicardZero k F) = QuotientAddGroup.mk b ↔
      IsPrincipalValuationDivisor₂ (tDiv k ((a : HDiv k F) - (b : HDiv k F))) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, hG.isPrincipalIff, ← (Prin k F).neg_mem_iff]
  have : (((-a + b : DegreeZeroDivisors k F)) : HDiv k F) = -((a : HDiv k F) - (b : HDiv k F)) := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
  rw [this, neg_neg]

theorem cls_eq_iff (D E : TorsionDegreeZeroDivisor F n) : cls hG n D = cls hG n E ↔ IsPrincipalValuationDivisor₂ (D.1 - E.1) := by
  unfold cls
  rw [mk_eq_iff hG, map_sub, tDiv_lft_eq_val, tDiv_lft_eq_val]

theorem cls_mem (D : TorsionDegreeZeroDivisor F n) : cls hG n D ∈ picTors k F n := by
  show n • cls hG n D = 0
  unfold cls
  rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_zero, mk_eq_iff hG]
  simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero, sub_zero, map_nsmul, tDiv_lft_eq_val]
  rw [← natCast_zsmul]
  exact D.2.2.2

end PicZeroTorsionComparison

open PicZeroTorsionComparison in
theorem tPicCard {k F : Type} [Field k] [Field F] [Algebra k F] (hG : AlgClosedFunctionFieldProperties k (F := F)) (n : ℕ) :
    valuationPicZeroTorsionCard F n = Nat.card (picTors k F n) := by
  unfold valuationPicZeroTorsionCard
  let Φ : Quot (fun D E : TorsionDegreeZeroDivisor F n => IsPrincipalValuationDivisor₂ (D.1 - E.1)) → picTors k F n :=
    Quot.lift (fun D => ⟨cls hG n D, cls_mem hG n D⟩)
      (fun D E h => Subtype.ext ((cls_eq_iff hG n D E).2 h))
  refine Nat.card_congr (Equiv.ofBijective Φ ⟨?_, ?_⟩)
  · rintro ⟨D⟩ ⟨E⟩ h
    exact Quot.sound ((cls_eq_iff hG n D E).1 (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    induction x using QuotientAddGroup.induction_on with
    | H a =>
    have hdeg : valuationSubringDivisorDegree (tDiv k (a : HDiv k F)) = 0 := by
      rw [hG.deg]; exact a.2
    have hx' : n • (QuotientAddGroup.mk a : PicardZero k F) = 0 := hx
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_zero, mk_eq_iff hG] at hx'
    simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero, sub_zero, map_nsmul] at hx'
    rw [← natCast_zsmul] at hx'
    let D : TorsionDegreeZeroDivisor F n := ⟨tDiv k (a : HDiv k F), tDiv_top _, hdeg, hx'⟩
    refine ⟨Quot.mk _ D, Subtype.ext ?_⟩
    show cls hG n D = _
    unfold cls
    congr 1
    apply Subtype.ext
    apply tDiv_injective k
    rw [tDiv_lft_eq_val]

theorem tPicLeaf : TGenLeaf → TPicLeaf := by
  intro h k F _ _ _ hk hF hV n
  exact tPicCard (h k F hk hF hV) n

end G
end PadicSections

end
