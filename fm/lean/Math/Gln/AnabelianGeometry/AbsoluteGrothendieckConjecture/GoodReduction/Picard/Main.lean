import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k}

theorem pic_mul {f g : X.F} {D E : Dv k X.F} (hf : IsDiv X f D) (hg : IsDiv X g E) : IsDiv X (f * g) (D + E) :=
  ⟨mul_ne_zero hf.1 hg.1, fun V => by
    rw [Finsupp.add_apply, hf.2, hg.2, ClassGroupPTorsion.C.ord_mul V hf.1 hg.1]⟩

theorem pic_inv {f : X.F} {D : Dv k X.F} (hf : IsDiv X f D) : IsDiv X f⁻¹ (-D) :=
  ⟨inv_ne_zero hf.1, fun V => by rw [Finsupp.neg_apply, hf.2, ClassGroupPTorsion.C.ord_inv]⟩

theorem pic_one : IsDiv X 1 0 := ⟨one_ne_zero, fun V => by rw [ClassGroupPTorsion.C.ord_one]; rfl⟩

theorem isDiv_div_of_ne_zero {f : X.F} (hf : f ≠ 0) : IsDiv X f (ClassGroupPTorsion.C.dv k f) := ⟨hf, fun _ => rfl⟩

theorem mem_principalDivisors_iff_exists_isDiv (D : Dv k X.F) : D ∈ PrincipalDivisors₂ X ↔ ∃ f : X.F, IsDiv X f D := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure h⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨1, pic_one⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hy
    exact ⟨_, pic_mul hf hg⟩
  | neg x _ hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨_, pic_inv hf⟩

theorem mem_degreeZero_of_isDiv {f : X.F} {D : Dv k X.F} (hf : IsDiv X f D) : D ∈ DegreeZeroDivisors₂ X := by
  have e : D = ClassGroupPTorsion.C.dv k f := Finsupp.ext hf.2
  have h := ClassGroupPTorsion.C.deg_principal_divisor_eq_zero₃ (k := k) f
  rw [← e] at h
  exact h

theorem pic_eq {x y : J X} {E E' : Dv k X.F} (hx : Rep x E) (hy : Rep y E') :
    x = y ↔ ∃ f : X.F, IsDiv X f (E - E') := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨h', rfl⟩ := hy
  rw [← mem_principalDivisors_iff_exists_isDiv]
  refine (QuotientAddGroup.eq_iff_sub_mem (N := (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X))).trans ?_
  rw [AddSubgroup.mem_addSubgroupOf]
  rfl

theorem pic_add {x y : J X} {E E' : Dv k X.F} (hx : Rep x E) (hy : Rep y E') : Rep (x + y) (E + E') := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨h', rfl⟩ := hy
  exact ⟨add_mem h h', rfl⟩

theorem pic_neg {x : J X} {E : Dv k X.F} (hx : Rep x E) : Rep (-x) (-E) := by
  obtain ⟨h, rfl⟩ := hx
  exact ⟨neg_mem h, rfl⟩

theorem pic_zero : Rep (0 : J X) 0 := ⟨zero_mem _, rfl⟩

theorem pic_zsmul {x : J X} {E : Dv k X.F} (n : ℤ) (hx : Rep x E) : Rep (n • x) (n • E) := by
  obtain ⟨h, rfl⟩ := hx
  exact ⟨zsmul_mem h n, rfl⟩

theorem pic_ex (x : J X) : ∃ E : Dv k X.F, Rep x E := by
  obtain ⟨⟨E, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective (s := (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)) x
  exact ⟨E, h, rfl⟩

theorem rep_zero_of_isDiv {f : X.F} {D : Dv k X.F} (hf : IsDiv X f D) : Rep (0 : J X) D := by
  have h : Rep (QuotientAddGroup.mk (⟨D, mem_degreeZero_of_isDiv hf⟩ : DegreeZeroDivisors₂ X) : DegreeZeroDivisors₂ X ⧸ (PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)) D := ⟨_, rfl⟩
  have e := (pic_eq h pic_zero).2 ⟨f, by rwa [sub_zero]⟩
  exact e ▸ h

theorem pic_move {x : J X} {E D : Dv k X.F} {f : X.F} (hx : Rep x E) (hf : IsDiv X f D) : Rep x (E + D) := by
  have h := pic_add hx (rep_zero_of_isDiv hf)
  rwa [add_zero] at h

theorem pic_of : PicardGroupStatement X := by
  refine ⟨pic_ex, fun x y E E' hx hy => ⟨pic_add hx hy, pic_neg hx, pic_eq hx hy⟩,
    fun x E D f hx hf => pic_move hx hf, fun x E n hx => pic_zsmul n hx, fun x E n hx => ?_,
    fun f hf => ⟨_, isDiv_div_of_ne_zero hf, rep_zero_of_isDiv (isDiv_div_of_ne_zero hf)⟩, fun x S => ?_⟩
  · have h := pic_zsmul (n : ℤ) hx
    rw [natCast_zsmul, natCast_zsmul] at h
    rw [eq_comm, pic_eq pic_zero h, zero_sub]
  · obtain ⟨E, hE⟩ := pic_ex x
    obtain ⟨f, hf⟩ := ClassGroupPTorsion.C.approx S (fun _ => (0 : X.F)) fun V => -E V
    by_cases h0 : f = 0
    · refine ⟨E, hE, fun Q hQ => absurd ?_ (hf Q hQ).1⟩
      rw [h0, sub_zero]
    refine ⟨_, pic_move hE (isDiv_div_of_ne_zero h0), fun Q hQ => ?_⟩
    have h := (hf Q hQ).2
    rw [sub_zero] at h
    rw [Finsupp.add_apply, ClassGroupPTorsion.C.principalDivisor_apply₂, h, add_neg_cancel]

end
end AbsoluteGrothendieck.GoodReductionLogForms
