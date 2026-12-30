import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.OneUnits
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {K : Type} [NormedCommRing K] (C : Ce K)
include C

theorem units_mul_oneUnits_A_B : ∃ P : AddSubgroup (Additive Kˣ), ∀ g : Additive Kˣ,
    g ∈ P ↔ ∃ x ∈ C.A, ∃ y ∈ C.B, U1 x ∧ U1 y ∧ ((Additive.toMul g : Kˣ) : K) = x * y := by
  refine ⟨{ carrier := {g | ∃ x ∈ C.A, ∃ y ∈ C.B, U1 x ∧ U1 y ∧ ((Additive.toMul g : Kˣ) : K) = x * y},
            add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, fun g => Iff.rfl⟩
  · rintro g g' ⟨x, hx, y, hy, ux, uy, e⟩ ⟨x', hx', y', hy', ux', uy', e'⟩
    refine ⟨x * x', C.A.mul_mem hx hx', y * y', C.B.mul_mem hy hy',
      lt_of_le_of_lt (norm_mul_oneUnit_sub_one_le_max C ux') (max_lt ux ux'),
      lt_of_le_of_lt (norm_mul_oneUnit_sub_one_le_max C uy') (max_lt uy uy'), ?_⟩
    simp only [toMul_add, Units.val_mul, e, e']; ring
  · refine ⟨1, C.A.one_mem, 1, C.B.one_mem, ?_, ?_, ?_⟩
    · show ‖(1 : K) - 1‖ < 1; simp
    · show ‖(1 : K) - 1‖ < 1; simp
    · simp
  · rintro g ⟨x, hx, y, hy, ux, uy, e⟩
    obtain ⟨x', hx', ex, nx⟩ := exists_oneUnit_inverse_mem_closed_subring C C.A (isClosed_subring_A C) ux hx
    obtain ⟨y', hy', ey, ny⟩ := exists_oneUnit_inverse_mem_closed_subring C C.B C.um.2.2.2 uy hy
    refine ⟨x', hx', y', hy', lt_of_le_of_lt nx ux, lt_of_le_of_lt ny uy, ?_⟩
    show ((Additive.toMul (-g) : Kˣ) : K) = x' * y'
    rw [toMul_neg]
    set U := Additive.toMul g
    calc ((U⁻¹ : Kˣ) : K) = ((U⁻¹ : Kˣ) : K) * ((U : K) * (x' * y')) := by
          rw [e, show x * y * (x' * y') = (x * x') * (y * y') by ring, ex, ey]; ring
    _ = x' * y' := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem mem_closure_iff_oneUnit_mul_oneUnit (g : Additive Kˣ) :
    g ∈ AddSubgroup.closure {u : Additive Kˣ | U1 ((Additive.toMul u : Kˣ) : K) ∧
      (((Additive.toMul u : Kˣ) : K) ∈ C.A ∨ ((Additive.toMul u : Kˣ) : K) ∈ C.B)} ↔
    ∃ x ∈ C.A, ∃ y ∈ C.B, U1 x ∧ U1 y ∧ ((Additive.toMul g : Kˣ) : K) = x * y := by
  obtain ⟨P, hP⟩ := units_mul_oneUnits_A_B C
  have one1 : U1 (1 : K) := by show ‖(1 : K) - 1‖ < 1; simp
  constructor
  · intro hg
    have hle : AddSubgroup.closure {u : Additive Kˣ | U1 ((Additive.toMul u : Kˣ) : K) ∧
      (((Additive.toMul u : Kˣ) : K) ∈ C.A ∨ ((Additive.toMul u : Kˣ) : K) ∈ C.B)} ≤ P := by
      rw [AddSubgroup.closure_le]
      rintro u ⟨hu, hA | hB⟩
      · exact (hP u).2 ⟨_, hA, 1, C.B.one_mem, hu, one1, (mul_one _).symm⟩
      · exact (hP u).2 ⟨1, C.A.one_mem, _, hB, one1, hu, (one_mul _).symm⟩
    exact (hP g).1 (hle hg)
  · rintro ⟨x, hx, y, hy, ux, uy, e⟩
    obtain ⟨x', ex, -⟩ := exists_oneUnit_inverse_norm_sub_one_le C ux
    obtain ⟨y', ey, -⟩ := exists_oneUnit_inverse_norm_sub_one_le C uy
    have hxu : IsUnit x := IsUnit.of_mul_eq_one x' ex
    have hyu : IsUnit y := IsUnit.of_mul_eq_one y' ey
    have : g = Additive.ofMul hxu.unit + Additive.ofMul hyu.unit := by
      apply Additive.toMul.injective
      apply Units.ext
      simp [e]
    rw [this]
    refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.subset_closure ?_)
    · exact ⟨by simpa using ux, Or.inl (by simpa using hx)⟩
    · exact ⟨by simpa using uy, Or.inr (by simpa using hy)⟩

theorem unitClass_eq_mk {u : K} (hu : IsUnit u) : C.cl u = QuotientAddGroup.mk (Additive.ofMul hu.unit) := by
  simp only [Ce.cl, dif_pos hu]

theorem unitClass_mul_and_eq_iff (u v : K) (hu : IsUnit u) (hv : IsUnit v) : C.cl (u * v) = C.cl u + C.cl v ∧
    (C.cl u = C.cl v ↔ ∃ x ∈ C.A, ∃ y ∈ C.B, U1 x ∧ U1 y ∧ u = v * x * y) := by
  constructor
  · rw [unitClass_eq_mk C (hu.mul hv), unitClass_eq_mk C hu, unitClass_eq_mk C hv, ← QuotientAddGroup.mk_add]
    congr 1
    apply Additive.toMul.injective
    apply Units.ext
    simp
  · rw [unitClass_eq_mk C hu, unitClass_eq_mk C hv, eq_comm, QuotientAddGroup.eq, mem_closure_iff_oneUnit_mul_oneUnit]
    simp only [toMul_add, toMul_neg, toMul_ofMul, Units.val_mul]
    refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [Units.inv_mul_eq_iff_eq_mul, IsUnit.unit_spec, IsUnit.unit_spec, mul_assoc]

end
end PadicSections.G.LocalCurveModels
