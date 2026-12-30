import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm dv RiemannRochSubspace₄)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

abbrev placeSumDivisor {I : Type} [Fintype I] (P : I → Place k X.F) : Dv k X.F := ∑ i : I, Finsupp.single (P i) (1 : ℤ)

theorem deg_placeSumDivisor {I : Type} [Fintype I] (P : I → Place k X.F) : deg (placeSumDivisor P) = Fintype.card I := by
  have h : ∀ s : Finset I, deg (∑ i ∈ s, Finsupp.single (P i) (1 : ℤ) : Dv k X.F) = s.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (FunctionFieldAdelesRiemannRoch.deg_zero (k := k) (F := X.F))
    | insert i s hi ih => rw [Finset.sum_insert hi, FunctionFieldAdelesRiemannRoch.deg_add, ih, FunctionFieldAdelesRiemannRoch.deg_single, Finset.card_insert_of_notMem hi]; push_cast; ring
  exact h Finset.univ
theorem placeSumDivisor_apply_of_injective {I : Type} [Fintype I] {P : I → Place k X.F} (hP : Function.Injective P) (i : I) :
    placeSumDivisor P (P i) = 1 := by
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i, Finsupp.single_eq_same]
  · intro j _ hj; exact Finsupp.single_eq_of_ne fun h => hj (hP h).symm
  · intro h; exact absurd (Finset.mem_univ i) h
theorem placeSumDivisor_apply_of_forall_ne {I : Type} [Fintype I] {P : I → Place k X.F} {V : Place k X.F} (h : ∀ i : I, P i ≠ V) :
    placeSumDivisor P V = 0 := by
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (h j).symm
theorem placeSumDivisor_nonneg {I : Type} [Fintype I] (P : I → Place k X.F) (V : Place k X.F) : 0 ≤ placeSumDivisor P V := by
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_nonneg fun j _ => Finsupp.single_nonneg.2 zero_le_one V
theorem one_le_placeSumDivisor_apply {I : Type} [Fintype I] (P : I → Place k X.F) (i : I) : 1 ≤ placeSumDivisor P (P i) := by
  rw [Finsupp.finset_sum_apply]
  have h := Finset.single_le_sum (f := fun j : I => (Finsupp.single (P j) (1 : ℤ) : Dv k X.F) (P i))
    (fun j _ => Finsupp.single_nonneg.2 zero_le_one (P i)) (Finset.mem_univ i)
  simpa using h
theorem mem_place_of_mem_linearSystem {H : Dv k X.F} {f : X.F} (hf : f ∈ RiemannRochSubspace₄ H) {V : Place k X.F} (hV : H V = 0) : f ∈ V.1 := by
  rcases (FunctionFieldAdelesRiemannRoch.mem_riemannRochSpace_iff₆ H f).1 hf with h | h
  · rw [h]; exact V.1.zero_mem
  · have := h V
    rw [hV, neg_zero] at this
    exact (FunctionFieldAdelesRiemannRoch.mem_iff_ord V f).2 this
theorem placeSumDivisor_sub_le_divisor {I : Type} [Fintype I] {P : I → Place k X.F} (hP : Function.Injective P) {H : Dv k X.F}
    (hH : ∀ i : I, H (P i) = 0) {f : X.F} (hf : f ∈ RiemannRochSubspace₄ H) (h0 : f ≠ 0) (hv : ∀ i : I, Val (P i) f 0) :
    placeSumDivisor P - H ≤ dv k f := by
  intro V
  rw [Finsupp.sub_apply, FunctionFieldAdelesRiemannRoch.principal_divisor_apply_eq_ord]
  by_cases h : ∃ i : I, P i = V
  · obtain ⟨i, rfl⟩ := h
    rw [placeSumDivisor_apply_of_injective hP, hH, sub_zero]
    exact (place_val_zero_iff.1 (hv i)).resolve_left h0
  · rw [placeSumDivisor_apply_of_forall_ne fun i hi => h ⟨i, hi⟩, zero_sub]
    exact ((FunctionFieldAdelesRiemannRoch.mem_riemannRochSpace_iff₆ H f).1 hf).resolve_left h0 V
theorem sum_class_eq_zero_iff_exists_divisor_eq {I : Type} [Fintype I] (P Z : I → Place k X.F) :
    ∑ i : I, cl (P i) (Z i) = 0 ↔ ∃ f : X.F, f ≠ 0 ∧ dv k f = placeSumDivisor P - placeSumDivisor Z := by
  have h := rep_finset_sum Finset.univ (fun i : I => cl (P i) (Z i)) _ fun i _ => rep_cl_single_sub_single (P i) (Z i)
  rw [GoodReductionLogForms.pic_eq h GoodReductionLogForms.pic_zero, sub_zero, Finset.sum_sub_distrib]
  exact exists_congr fun f => and_congr_right fun _ =>
    ⟨fun h => Finsupp.ext fun V => (h V).symm, fun h V => by rw [← FunctionFieldAdelesRiemannRoch.principal_divisor_apply_eq_ord, h]⟩
theorem dv_mul_of_ne_zero {f g : X.F} (hf : f ≠ 0) (hg : g ≠ 0) : dv k (f * g) = dv k f + dv k g :=
  Finsupp.ext fun V => FunctionFieldAdelesRiemannRoch.ord_mul V hf hg
theorem dv_div_of_ne_zero {f g : X.F} (hf : f ≠ 0) (hg : g ≠ 0) : dv k (f / g) = dv k f - dv k g :=
  Finsupp.ext fun V => FunctionFieldAdelesRiemannRoch.ord_div V hf hg
theorem mem_linearSystem_of_neg_le_divisor {H : Dv k X.F} {f : X.F} (h : -H ≤ dv k f) : f ∈ RiemannRochSubspace₄ H := (FunctionFieldAdelesRiemannRoch.mem_riemannRochSpace_iff₆ H f).2 (Or.inr fun V => h V)
theorem exists_function_separating_places {Z Z' : Place k X.F} (h : Z ≠ Z') : ∃ f : X.F, f ∈ Z.1 ∧ f ∈ Z'.1 ∧ vl Z f ≠ vl Z' f := by
  classical
  obtain ⟨f, hf⟩ := FunctionFieldAdelesRiemannRoch.approx {Z, Z'} (fun _ => (0 : X.F)) (fun V => if V = Z then 1 else 0)
  have h1 := hf Z (by simp)
  have h2 := hf Z' (by simp)
  simp only [sub_zero, if_true, if_neg h.symm] at h1 h2
  have h3 : Val Z f 0 := place_val_zero_iff.2 (Or.inr h1.2.ge)
  have h4 : f ∈ Z'.1 := (FunctionFieldAdelesRiemannRoch.mem_iff_ord _ _).2 h2.2.ge
  refine ⟨f, mem_place_of_val₈ h3, h4, fun e => ?_⟩
  have h5 := val_vl_of_mem h4
  rw [← e, vl_eq_of_val h3, place_val_zero_iff, h2.2] at h5
  exact h5.elim h1.1 (by omega)

end
end AbsoluteGrothendieck.CurvePlaceCharts
