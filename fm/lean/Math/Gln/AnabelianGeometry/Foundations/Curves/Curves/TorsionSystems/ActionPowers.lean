import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionSystems.ReductionDefs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

section Gen

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisorPushPow_zero (s : ConstantPreservingAut₃ k F) (x : HDiv k F) : DivisorPushPow s 0 x = x := by
  rw [DivisorPushPow, pow_zero]; rfl

theorem divisorPushPow_succ (s : ConstantPreservingAut₃ k F) (i : ℕ) (x : HDiv k F) :
    DivisorPushPow s (i + 1) x = DivisorPushPow s i (HDiv.push s x) := by
  rw [DivisorPushPow, pow_succ]; rfl

theorem divisorPushPow_succ_eq_push (s : ConstantPreservingAut₃ k F) (i : ℕ) (x : HDiv k F) :
    DivisorPushPow s (i + 1) x = HDiv.push s (DivisorPushPow s i x) := by
  rw [DivisorPushPow, pow_succ']; rfl

theorem divisorPushPow_add (s : ConstantPreservingAut₃ k F) (i j : ℕ) (x : HDiv k F) :
    DivisorPushPow s (i + j) x = DivisorPushPow s i (DivisorPushPow s j x) := by
  rw [DivisorPushPow, pow_add]; rfl

theorem divisorPushPow_mem_principal (s : ConstantPreservingAut₃ k F) (i : ℕ) {x : HDiv k F} (hx : x ∈ Prin k F) :
    DivisorPushPow s i x ∈ Prin k F := by
  induction i generalizing x with
  | zero => rw [divisorPushPow_zero]; exact hx
  | succ i ih => rw [divisorPushPow_succ]; exact ih (push_mem_Prin s hx)

theorem place_push_comm (β s : ConstantPreservingAut₃ k F) (h : ∀ x, β.σ (s.σ x) = s.σ (β.σ x))
    (V : HPlace k F) : HPlace.push β (HPlace.push s V) = HPlace.push s (HPlace.push β V) := by
  have key : ∀ x : F, s.σ.symm (β.σ.symm x) = β.σ.symm (s.σ.symm x) := by
    intro x
    have hi : Function.Injective (fun y => β.σ (s.σ y)) := β.σ.injective.comp s.σ.injective
    apply hi
    simp only
    rw [RingEquiv.apply_symm_apply s.σ, RingEquiv.apply_symm_apply β.σ, h,
      RingEquiv.apply_symm_apply β.σ, RingEquiv.apply_symm_apply s.σ]
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  change s.σ.symm (β.σ.symm x) ∈ V.1 ↔ β.σ.symm (s.σ.symm x) ∈ V.1
  rw [key]

theorem divisor_push_comm₂ (β s : ConstantPreservingAut₃ k F) (h : ∀ x, β.σ (s.σ x) = s.σ (β.σ x))
    (x : HDiv k F) : HDiv.push β (HDiv.push s x) = HDiv.push s (HDiv.push β x) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact place_push_comm β s h V

theorem push_divisorPushPow_comm (β s : ConstantPreservingAut₃ k F) (h : ∀ x, β.σ (s.σ x) = s.σ (β.σ x)) (i : ℕ)
    (x : HDiv k F) : HDiv.push β (DivisorPushPow s i x) = DivisorPushPow s i (HDiv.push β x) := by
  induction i generalizing x with
  | zero => simp only [divisorPushPow_zero]
  | succ i ih => rw [divisorPushPow_succ, divisorPushPow_succ, ih, divisor_push_comm₂ β s h]

theorem div0_push (s : ConstantPreservingAut₃ k F) {x : HDiv k F} (hx : x ∈ DegreeZeroDivisors k F) :
    HDiv.push s x ∈ DegreeZeroDivisors k F := by
  have h := HDiv.deg_push placeDegreeAutInvariant_holds s x
  change degHom k F (HDiv.push s x) = 0
  change degHom k F x = 0 at hx
  change HDiv.deg (HDiv.push s x) = 0
  change HDiv.deg x = 0 at hx
  rw [h, hx]

end Gen

section Part

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F)

theorem addMonoidEnd_sum_zsmul_apply {M : Type} [AddCommGroup M] {ι : Type} (s : Finset ι)
    (a : ι → ℤ) (P : ι → AddMonoid.End M) (x : M) :
    (∑ i ∈ s, a i • P i) x = ∑ i ∈ s, a i • P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

theorem groupRingActionOnDivisors_apply (a : Fin D.C.l → ℤ) (x : HDiv D.kq D.C.Fb) :
    GroupRingActionOnDivisors D a x = ∑ i, a i • DivisorPushPow D.σq (i : ℕ) x :=
  addMonoidEnd_sum_zsmul_apply _ _ _ x

theorem groupRingActionOnDivisors_mem_principal (a : Fin D.C.l → ℤ) {y : HDiv D.kq D.C.Fb}
    (hy : y ∈ Prin D.kq D.C.Fb) : GroupRingActionOnDivisors D a y ∈ Prin D.kq D.C.Fb := by
  rw [groupRingActionOnDivisors_apply]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (divisorPushPow_mem_principal _ _ hy) _

theorem push_groupRingActionOnDivisors_comm (β : ConstantPreservingAut₃ D.kq D.C.Fb) (h : ∀ x, β.σ (D.σq.σ x) = D.σq.σ (β.σ x))
    (a : Fin D.C.l → ℤ) (x : HDiv D.kq D.C.Fb) :
    HDiv.push β (GroupRingActionOnDivisors D a x) = GroupRingActionOnDivisors D a (HDiv.push β x) := by
  rw [groupRingActionOnDivisors_apply, groupRingActionOnDivisors_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, push_divisorPushPow_comm β D.σq h]

variable {D}

theorem inIsotypicPart_zero (m : ℕ) : InIsotypicPart D m 0 :=
  ⟨(DegreeZeroDivisors D.kq D.C.Fb).zero_mem, by rw [smul_zero]; exact (Prin D.kq D.C.Fb).zero_mem,
    fun a _ => by rw [map_zero, sub_zero]; exact (Prin D.kq D.C.Fb).zero_mem⟩

theorem inIsotypicPart_add {m : ℕ} {x y : HDiv D.kq D.C.Fb} (hx : InIsotypicPart D m x)
    (hy : InIsotypicPart D m y) : InIsotypicPart D m (x + y) := by
  refine ⟨(DegreeZeroDivisors D.kq D.C.Fb).add_mem hx.1 hy.1, ?_, fun a ha => ?_⟩
  · rw [smul_add]; exact (Prin D.kq D.C.Fb).add_mem hx.2.1 hy.2.1
  · have := (Prin D.kq D.C.Fb).add_mem (hx.2.2 a ha) (hy.2.2 a ha)
    rw [map_add]
    convert this using 1
    abel

theorem part_zsmul {m : ℕ} {x : HDiv D.kq D.C.Fb} (hx : InIsotypicPart D m x) (n : ℤ) :
    InIsotypicPart D m (n • x) := by
  refine ⟨(DegreeZeroDivisors D.kq D.C.Fb).zsmul_mem hx.1 n, ?_, fun a ha => ?_⟩
  · rw [smul_comm]; exact (Prin D.kq D.C.Fb).zsmul_mem hx.2.1 n
  · have := (Prin D.kq D.C.Fb).zsmul_mem (hx.2.2 a ha) n
    rw [map_zsmul]
    convert this using 1
    rw [smul_sub]

theorem inIsotypicPart_sub {m : ℕ} {x y : HDiv D.kq D.C.Fb} (hx : InIsotypicPart D m x)
    (hy : InIsotypicPart D m y) : InIsotypicPart D m (x - y) := by
  have := inIsotypicPart_add hx (part_zsmul hy (-1))
  rw [neg_one_zsmul, ← sub_eq_add_neg] at this
  exact this

theorem inIsotypicPart_sum {m : ℕ} {ι : Type} (s : Finset ι) (x : ι → HDiv D.kq D.C.Fb)
    (hx : ∀ i ∈ s, InIsotypicPart D m (x i)) : InIsotypicPart D m (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact inIsotypicPart_zero m
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact inIsotypicPart_add (hx i (Finset.mem_insert_self i s))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem inIsotypicPart_of_sub_mem_principal {m : ℕ} {x x' : HDiv D.kq D.C.Fb} (hx : InIsotypicPart D m x)
    (hd : x' - x ∈ Prin D.kq D.C.Fb) (h0 : x' ∈ DegreeZeroDivisors D.kq D.C.Fb) : InIsotypicPart D m x' := by
  refine ⟨h0, ?_, fun a ha => ?_⟩
  · have := (Prin D.kq D.C.Fb).add_mem hx.2.1 ((Prin D.kq D.C.Fb).zsmul_mem hd ((D.q : ℤ) ^ m))
    convert this using 1
    rw [smul_sub]; abel
  · have := (Prin D.kq D.C.Fb).add_mem (hx.2.2 a ha)
      ((Prin D.kq D.C.Fb).sub_mem (groupRingActionOnDivisors_mem_principal D a hd) hd)
    convert this using 1
    rw [map_sub]; abel

theorem part_push (β : ConstantPreservingAut₃ D.kq D.C.Fb) (h : ∀ x, β.σ (D.σq.σ x) = D.σq.σ (β.σ x))
    {m : ℕ} {x : HDiv D.kq D.C.Fb} (hx : InIsotypicPart D m x) :
    InIsotypicPart D m (HDiv.push β x) := by
  refine ⟨div0_push β hx.1, ?_, fun a ha => ?_⟩
  · rw [← map_zsmul]; exact push_mem_Prin β hx.2.1
  · rw [← push_groupRingActionOnDivisors_comm D β h, ← map_sub]; exact push_mem_Prin β (hx.2.2 a ha)

end Part

end K
end PadicSections
