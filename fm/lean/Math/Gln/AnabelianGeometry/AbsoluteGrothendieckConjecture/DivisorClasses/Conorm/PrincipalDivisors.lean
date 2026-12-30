import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k}

theorem isDiv_iff_ne_zero_and_eq_div (f : X.F) (D : Dv k X.F) : IsDiv X f D ↔ f ≠ 0 ∧ D = AbsoluteGrothendieck.ClassGroupPTorsion.C.dv k f := by
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, Finsupp.ext fun V => by rw [h V, AbsoluteGrothendieck.ClassGroupPTorsion.C.principalDivisor_apply₂]⟩
  · rintro ⟨h0, rfl⟩
    exact ⟨h0, fun V => AbsoluteGrothendieck.ClassGroupPTorsion.C.principalDivisor_apply₂ f V⟩

theorem isDiv_dv_of_ne_zero {f : X.F} (hf : f ≠ 0) : IsDiv X f (AbsoluteGrothendieck.ClassGroupPTorsion.C.dv k f) := (isDiv_iff_ne_zero_and_eq_div f _).2 ⟨hf, rfl⟩

theorem isDiv_mul_add {f g : X.F} {D E : Dv k X.F} (hD : IsDiv X f D) (hE : IsDiv X g E) : IsDiv X (f * g) (D + E) :=
  ⟨mul_ne_zero hD.1 hE.1, fun V => by
    rw [Finsupp.add_apply, hD.2 V, hE.2 V, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_mul V hD.1 hE.1]⟩

theorem isDiv_inv_neg {f : X.F} {D : Dv k X.F} (hD : IsDiv X f D) : IsDiv X f⁻¹ (-D) :=
  ⟨inv_ne_zero hD.1, fun V => by rw [Finsupp.neg_apply, hD.2 V, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_inv]⟩

theorem isDiv_one_zero : IsDiv X (1 : X.F) 0 := ⟨one_ne_zero, fun V => by rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_one]; rfl⟩

theorem eq_of_isDiv_of_isDiv {f : X.F} {D E : Dv k X.F} (hD : IsDiv X f D) (hE : IsDiv X f E) : D = E :=
  Finsupp.ext fun V => by rw [hD.2 V, hE.2 V]

theorem mem_Pr_iff_exists_isDiv (D : Dv k X.F) : D ∈ PrincipalDivisors₂ X ↔ ∃ f : X.F, IsDiv X f D := by
  constructor
  · intro h
    refine AddSubgroup.closure_induction (fun x hx => hx) ⟨1, isDiv_one_zero⟩
      (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_) h
    · obtain ⟨f, hf⟩ := hx
      obtain ⟨g, hg⟩ := hy
      exact ⟨f * g, isDiv_mul_add hf hg⟩
    · obtain ⟨f, hf⟩ := hx
      exact ⟨f⁻¹, isDiv_inv_neg hf⟩
  · intro h
    exact AddSubgroup.subset_closure h

theorem mem_Dz_iff_deg_eq_zero (D : Dv k X.F) : D ∈ DegreeZeroDivisors₂ X ↔ deg D = 0 := by
  rw [DegreeZeroDivisors₂, AddMonoidHom.mem_ker, Finsupp.liftAddHom_apply]
  rfl

theorem deg_isDiv {f : X.F} {D : Dv k X.F} (hD : IsDiv X f D) : deg D = 0 := by
  rw [((isDiv_iff_ne_zero_and_eq_div f D).1 hD).2]
  exact AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_principal_divisor_eq_zero₃ f

theorem principal_le_degreeZero : PrincipalDivisors₂ X ≤ DegreeZeroDivisors₂ X := fun D hD => by
  obtain ⟨f, hf⟩ := (mem_Pr_iff_exists_isDiv D).1 hD
  exact (mem_Dz_iff_deg_eq_zero D).2 (deg_isDiv hf)

def degreeZeroDivisorClass (D : DegreeZeroDivisors₂ X) : J X := (QuotientAddGroup.mk D : DegreeZeroDivisors₂ X ⧸ (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X))

theorem degreeZeroDivisorClass_surjective (x : J X) : ∃ D : DegreeZeroDivisors₂ X, degreeZeroDivisorClass D = x :=
  QuotientAddGroup.mk_surjective (s := (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)) x

theorem rep_iff_eq_degreeZeroDivisorClass (x : J X) (D : Dv k X.F) : Rep x D ↔ ∃ h : D ∈ DegreeZeroDivisors₂ X, x = degreeZeroDivisorClass ⟨D, h⟩ := Iff.rfl

theorem degreeZeroDivisorClass_eq_iff_isDiv_sub (D E : DegreeZeroDivisors₂ X) : degreeZeroDivisorClass D = degreeZeroDivisorClass E ↔ ∃ f : X.F, IsDiv X f ((D : Dv k X.F) - E) := by
  exact (QuotientAddGroup.eq_iff_sub_mem (N := (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X))).trans
    (AddSubgroup.mem_addSubgroupOf.trans (mem_Pr_iff_exists_isDiv _))

theorem divisorClass_rep_add {x y : J X} {D E : Dv k X.F} (hx : Rep x D) (hy : Rep y E) : Rep (x + y) (D + E) := by
  obtain ⟨hD, rfl⟩ := hx
  obtain ⟨hE, rfl⟩ := hy
  exact ⟨add_mem hD hE, rfl⟩

theorem rep_zsmul {x : J X} {D : Dv k X.F} (hx : Rep x D) (n : ℤ) : Rep (n • x) (n • D) := by
  obtain ⟨hD, rfl⟩ := hx
  exact ⟨zsmul_mem hD n, rfl⟩

theorem divisorClass_rep_neg {x : J X} {D : Dv k X.F} (hx : Rep x D) : Rep (-x) (-D) := by
  obtain ⟨hD, rfl⟩ := hx
  exact ⟨neg_mem hD, rfl⟩

theorem exists_divisorClass_rep (x : J X) : ∃ D : Dv k X.F, Rep x D := by
  obtain ⟨D, rfl⟩ := degreeZeroDivisorClass_surjective x
  exact ⟨D, D.2, rfl⟩

theorem divisorClass_eq_iff_isDiv_sub_of_rep {x y : J X} {D E : Dv k X.F} (hx : Rep x D) (hy : Rep y E) :
    x = y ↔ ∃ f : X.F, IsDiv X f (D - E) := by
  obtain ⟨hD, rfl⟩ := hx
  obtain ⟨hE, rfl⟩ := hy
  exact degreeZeroDivisorClass_eq_iff_isDiv_sub ⟨D, hD⟩ ⟨E, hE⟩

theorem divisorClass_eq_of_rep_of_rep {x y : J X} {D : Dv k X.F} (hx : Rep x D) (hy : Rep y D) : x = y :=
  (divisorClass_eq_iff_isDiv_sub_of_rep hx hy).2 ⟨1, by rw [sub_self]; exact isDiv_one_zero⟩

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
