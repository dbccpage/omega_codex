import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.SubfieldModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension.DivisorExtension

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RC0InjSec

variable {k0 k : Type} [Field k0] [IsAlgClosed k0] [CharZero k0] [Field k] [IsAlgClosed k]
  [CharZero k] [Algebra k0 k] {F0 F : Type} [Field F0] [Algebra (RatFunc k0) F0]
  [FiniteDimensional (RatFunc k0) F0] [Algebra k0 F0] [IsScalarTower k0 (RatFunc k0) F0]
  [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] {ι : F0 →+* F}

noncomputable def RC0Inj_up (hι : IsConstExt k0 k ι) : B.HDiv k0 F0 →+ B.HDiv k F :=
  Finsupp.mapDomain.addMonoidHom (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_up hι)

theorem RC0Inj_div (hι : IsConstExt k0 k ι) (hd0 : PlacesDiscreteOfDegreeOne k0 F0) (hd : PlacesDiscreteOfDegreeOne k F)
    {f : F0} (hf : f ≠ 0) {D : B.HDiv k0 F0} (hD : B.IsDivOf k0 F0 f D) :
    B.IsDivOf k F (ι f) (RC0Inj_up hι D) := by
  have hf' : ι f ≠ 0 := (map_ne_zero ι).mpr hf
  obtain ⟨E, hE⟩ := hd.2.1 (ι f) hf'
  have hEq : E = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_up hι D := by
    refine AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_eq_up hι D E (fun V' V hV => ?_) (fun V' hV => ?_)
    · exact (ord_eq_divisor_apply hd hE V').symm.trans
        ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_ord hι hV f).trans (ord_eq_divisor_apply hd0 hD V))
    · exact (ord_eq_divisor_apply hd hE V').symm.trans (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_ord_not hι hV hf)
  have h2 : RC0Inj_up hι D = E := hEq.symm
  rw [h2]
  exact hE

theorem RC0Inj_deg (hι : IsConstExt k0 k ι) (hd0 : PlacesDiscreteOfDegreeOne k0 F0) (hd : PlacesDiscreteOfDegreeOne k F)
    (D : B.HDiv k0 F0) : B.HDiv.deg (RC0Inj_up hι D) = B.HDiv.deg D := by
  rw [divisor_deg_eq_riemannRoch_deg₂ hd, divisor_deg_eq_riemannRoch_deg₂ hd0]
  exact AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_deg hι D

theorem constantExtension_mem_principal (hι : IsConstExt k0 k ι) (hd0 : PlacesDiscreteOfDegreeOne k0 F0) (hd : PlacesDiscreteOfDegreeOne k F)
    (D : B.HDiv k0 F0) (h : D ∈ B.Prin k0 F0) : RC0Inj_up hι D ∈ B.Prin k F := by
  obtain ⟨f, hf, hD⟩ := h
  exact ⟨ι f, (map_ne_zero ι).mpr hf, RC0Inj_div hι hd0 hd hf hD⟩

noncomputable def ConstExtDegreeZeroDivisorHom (hι : IsConstExt k0 k ι) (hd0 : PlacesDiscreteOfDegreeOne k0 F0)
    (hd : PlacesDiscreteOfDegreeOne k F) : B.DegreeZeroDivisors k0 F0 →+ B.DegreeZeroDivisors k F :=
  ((RC0Inj_up hι).comp (B.DegreeZeroDivisors k0 F0).subtype).codRestrict (B.DegreeZeroDivisors k F) (fun D => by
    have h : B.HDiv.deg (D : B.HDiv k0 F0) = 0 := AddMonoidHom.mem_ker.1 D.2
    refine AddMonoidHom.mem_ker.2 ?_
    show B.HDiv.deg (RC0Inj_up hι (D : B.HDiv k0 F0)) = 0
    rw [RC0Inj_deg hι hd0 hd]
    exact h)

noncomputable def RC0Inj_pic (hι : IsConstExt k0 k ι) (hd0 : PlacesDiscreteOfDegreeOne k0 F0)
    (hd : PlacesDiscreteOfDegreeOne k F) : B.PicardZero k0 F0 →+ B.PicardZero k F :=
  QuotientAddGroup.map _ _ (ConstExtDegreeZeroDivisorHom hι hd0 hd) (fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    exact constantExtension_mem_principal hι hd0 hd _ (AddSubgroup.mem_addSubgroupOf.1 hD))

theorem RC0Inj_back (hι : IsConstExt k0 k ι) (hd0 : PlacesDiscreteOfDegreeOne k0 F0) (hd : PlacesDiscreteOfDegreeOne k F)
    (hDP : ∀ D ∈ B.Prin k0 F0, B.HDiv.deg D = 0) (D : B.HDiv k0 F0) (hD0 : B.HDiv.deg D = 0)
    (h : RC0Inj_up hι D ∈ B.Prin k F) : D ∈ B.Prin k0 F0 := by
  obtain ⟨h', hh', hhD⟩ := h
  have hinv : B.IsDivOf k F h'⁻¹ (-(RC0Inj_up hι D)) := fun V t ht => by
    rw [map_inv₀, hhD V t ht, Finsupp.neg_apply, zpow_neg]
  have hmem : h'⁻¹ ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_up hι D) := by
    refine Or.inr fun V' => ?_
    exact le_of_eq ((ord_eq_divisor_apply hd hinv V').trans (Finsupp.neg_apply _ _)).symm
  have hExt := ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.functionField_extensionStatement_holds k0 F0) k F ι hι).2 D (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_up hι D)
    (fun V' V hV => by
      obtain rfl := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_up_eq hι hV
      exact AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_up_apply_up hι D V)
    (fun V' hV => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_up_apply_not hι D hV)
  have hspan := hExt.2.2.2.1
  have hne : ∃ f ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D, f ≠ 0 := by
    by_contra hno
    push Not at hno
    have hsub : ι '' AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D ⊆ ((⊥ : Submodule k F) : Set F) := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hno f hf, map_zero]
      exact Submodule.zero_mem _
    have h1 : h'⁻¹ ∈ ((Submodule.span k (ι '' AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D) : Submodule k F) : Set F) := by
      rw [hspan]; exact hmem
    have h2 := Submodule.span_le.2 hsub h1
    exact inv_ne_zero hh' ((Submodule.mem_bot k).1 h2)
  obtain ⟨f, hfL, hf0⟩ := hne
  obtain ⟨E0, hE0⟩ := hd0.2.1 f hf0
  have hpos : ∀ V : B.HPlace k0 F0, 0 ≤ (E0 + D) V := fun V => by
    rcases hfL with h0 | hL
    · exact absurd h0 hf0
    · have h1 : -(D V) ≤ E0 V := (hL V).trans_eq (ord_eq_divisor_apply hd0 hE0 V)
      rw [Finsupp.add_apply]
      linarith
  have hdE : B.HDiv.deg E0 = 0 := hDP E0 ⟨f, hf0, hE0⟩
  have hsum : B.HDiv.deg (E0 + D) = 0 := by
    have e := (B.degHom k0 F0).map_add E0 D
    change B.HDiv.deg (E0 + D) = B.HDiv.deg E0 + B.HDiv.deg D at e
    rw [e, hdE, hD0, add_zero]
  have hzero : E0 + D = 0 := by
    rw [divisor_deg_eq_riemannRoch_deg₂ hd0] at hsum
    unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg Finsupp.sum at hsum
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro V hV
    exact (Finsupp.mem_support_iff.1 hV)
      ((Finset.sum_eq_zero_iff_of_nonneg (fun W _ => hpos W)).1 hsum V hV)
  have hD : D = -E0 := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hzero
  rw [hD]
  exact (B.Prin k0 F0).neg_mem ⟨f, hf0, hE0⟩

theorem RC0Inj_pic_inj (hι : IsConstExt k0 k ι) (hd0 : PlacesDiscreteOfDegreeOne k0 F0)
    (hd : PlacesDiscreteOfDegreeOne k F) (hDP : ∀ D ∈ B.Prin k0 F0, B.HDiv.deg D = 0) :
    Function.Injective (RC0Inj_pic hι hd0 hd) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [RC0Inj_pic, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at hx
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact RC0Inj_back hι hd0 hd hDP D0.1 (AddMonoidHom.mem_ker.1 D0.2) hx

end RC0InjSec

theorem RC0Inj_main (hF : IsFunFieldOfFiniteOverRatFunc) : PicZeroTorsionConstantExtInjective := by
  intro k0 k _ _ _ _ _ _ _ F0 F _ _ _ _ _ _ _ _ _ _ ι hι N
  have hd0 := placesDiscreteOfDegreeOne_of_isFunField V.CBaseT_base (hF k0 F0)
  have hd := placesDiscreteOfDegreeOne_of_isFunField V.CBaseT_base (hF k F)
  have hDP : ∀ D ∈ B.Prin k0 F0, B.HDiv.deg D = 0 := fun D hD' =>
    V.principalDegreeZeroOfBaseFacts_holds V.CBaseT_base riemannRoch_algClosed k0 F0 (hF k0 F0) D hD'
  refine ⟨fun x => ⟨RC0Inj_pic hι hd0 hd x, ?_⟩, ?_⟩
  · have hx : N • (x : B.PicardZero k0 F0) = 0 := x.2
    show N • RC0Inj_pic hι hd0 hd x = 0
    rw [← map_nsmul, hx, map_zero]
  · intro x y hxy
    exact Subtype.ext (RC0Inj_pic_inj hι hd0 hd hDP (congrArg Subtype.val hxy))

end K
end PadicSections
