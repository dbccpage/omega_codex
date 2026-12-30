import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.ScalarAction

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)

section
variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F]

theorem scalarAut_continuous_and_scalar (a : ScalarAutGroup l F) : Continuous a.1.1 ∧ ActsByScalarOnHoms l a.1.1 (a.1.2 : ℤ_[l]) := a.2

variable (l F) in
def polyFixingSubgroup (m : ℕ) : Subgroup (ScalarAutGroup l F) where
  carrier := {a | wS l F a = 1 ∧ ∀ f : F → ℤ_[l], Pol l (m + 1) f → ∀ y : F, f (a.1.1 y) = f y}
  one_mem' := ⟨map_one _, fun _ _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun f hf y => by
    show f (a.1.1 (b.1.1 y)) = f y
    rw [ha.2 f hf, hb.2 f hf]⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1, inv_one], fun f hf y => by
    show f (a.1.1⁻¹ y) = f y
    have := ha.2 f hf (a.1.1⁻¹ y)
    rw [MulAut.apply_inv_self] at this
    exact this.symm⟩

theorem mem_polyFixingSubgroup {m : ℕ} {a : ScalarAutGroup l F} : a ∈ polyFixingSubgroup l F m ↔
    wS l F a = 1 ∧ ∀ f : F → ℤ_[l], Pol l (m + 1) f → ∀ y : F, f (a.1.1 y) = f y := Iff.rfl

theorem isHom_sub_of_mem_polyFixingSubgroup {m : ℕ} {a : ScalarAutGroup l F} (ha : a ∈ polyFixingSubgroup l F m) {f : F → ℤ_[l]}
    (hf : Pol l (m + 2) f) : IsHom l ⊤ (fun y => f (a.1.1 y) - f y) := by
  have hc : Continuous f := (pol_succ_iff_rightDiff.1 hf).1
  refine ⟨((hc.comp (scalarAut_continuous_and_scalar a).1).sub hc).continuousOn, fun y _ z _ => ?_⟩
  have e1 := (mem_polyFixingSubgroup.1 ha).2 (rightDiff (a.1.1 z) f) ((pol_succ_iff_rightDiff.1 hf).2 _) y
  have e2 := (mem_polyFixingSubgroup.1 ha).2 (fun w => f (y * w) - f w) (pol_left_translate_sub y hf) z
  simp only [rightDiff] at e1 e2
  simp only [map_mul]
  linear_combination e1 + e2

theorem J_normal (m : ℕ) : (polyFixingSubgroup l F m).Normal := by
  refine ⟨fun a ha β => mem_polyFixingSubgroup.2 ⟨?_, fun f hf y => ?_⟩⟩
  · rw [map_mul, map_mul, (mem_polyFixingSubgroup.1 ha).1, mul_one, map_inv, mul_inv_cancel]
  · show f (β.1.1 (a.1.1 (β.1.1⁻¹ y))) = f y
    have hf' := polynomialFun_comp_hom β.1.1 (fun a b => map_mul β.1.1 a b) (scalarAut_continuous_and_scalar β).1 hf
    have := (mem_polyFixingSubgroup.1 ha).2 _ hf' (β.1.1⁻¹ y)
    simp only [MulAut.apply_inv_self] at this
    exact this

end
end AbsoluteGrothendieck.GenusZeroProLGluing
