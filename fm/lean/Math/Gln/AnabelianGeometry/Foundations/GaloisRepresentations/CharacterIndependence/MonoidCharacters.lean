import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.MonoidCharacterIndependence
variable {K : Type} [Field K]
theorem sep {M : Type} [Ring M] [Algebra K M] {d e : ℕ} (f : M →ₐ[K] Matrix (Fin d) (Fin d) K) (g : M →ₐ[K] Matrix (Fin e) (Fin e) K)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hd : 1 ≤ d) (he : 1 ≤ e) (h : ∃ x, (g x).trace ≠ (f x).trace) :
    ∃ x, g x = 0 ∧ f x = 1 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  by_cases hk : ∀ x, g x = 0 → f x = 0
  · exfalso
    obtain ⟨x, hx⟩ := h
    let u : Matrix (Fin e) (Fin e) K →ₐ[K] Matrix (Fin d) (Fin d) K :=
      (Ideal.Quotient.liftₐ (RingHom.ker g) f hk).comp (Ideal.quotientKerAlgEquivOfSurjective hg).symm.toAlgHom
    have hu : ∀ y, u (g y) = f y := fun y => by
      have : (Ideal.quotientKerAlgEquivOfSurjective hg).symm (g y) = Ideal.Quotient.mk _ y := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      simp [u, this]; rfl
    have hb : Function.Bijective u := ⟨u.toRingHom.injective, fun z => by
      obtain ⟨y, rfl⟩ := hf z; exact ⟨_, hu y⟩⟩
    apply hx
    rw [← hu x]; exact (Matrix.trace_map (AlgEquiv.ofBijective u hb) (g x)).symm
  · push Not at hk
    obtain ⟨x, hx, hx'⟩ := hk
    let I : TwoSidedIdeal (Matrix (Fin d) (Fin d) K) := TwoSidedIdeal.mk' {y | ∃ x, g x = 0 ∧ f x = y} ⟨0, by simp⟩
      (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, by simp [ha, hb]⟩)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, by simp [ha]⟩)
      (by rintro y _ ⟨a, ha, rfl⟩; obtain ⟨b, rfl⟩ := hf y; exact ⟨b * a, by simp [ha]⟩)
      (by rintro _ y ⟨a, ha, rfl⟩; obtain ⟨b, rfl⟩ := hf y; exact ⟨a * b, by simp [ha]⟩)
    have := IsSimpleRing.one_mem_of_ne_zero_mem I hx' (by rw [TwoSidedIdeal.mem_mk']; exact ⟨x, hx, rfl⟩)
    rwa [TwoSidedIdeal.mem_mk'] at this
theorem ind [CharZero K] {W ι : Type} [Monoid W] [Fintype ι] (d : ι → ℕ) (π : (j : ι) → W →* Matrix (Fin (d j)) (Fin (d j)) K)
    (hd : ∀ j, 1 ≤ d j) (hs : ∀ j, Submodule.span K (Set.range (π j)) = ⊤) (c : ι → K) (t : W) (i : ι) (ht : IsUnit (π i t))
    (h : ∀ w, ∑ j, c j * (π j (w * t)).trace = 0) :
    ∑ j with ∀ w, (π j w).trace = (π i w).trace, c j = 0 := by
  let P := fun j => MonoidAlgebra.lift K _ W (π j)
  have hP : ∀ j w, P j (MonoidAlgebra.of K W w) = π j w := fun j w => by simp [P]
  have hsu : ∀ j, Function.Surjective (P j) := fun j y => by
    have : y ∈ LinearMap.range (P j).toLinearMap := by
      refine (Submodule.span_le.2 ?_ : Submodule.span K (Set.range (π j)) ≤ _) (by rw [hs]; trivial)
      rintro _ ⟨w, rfl⟩; exact ⟨_, hP j w⟩
    exact this
  have h1 : ∀ x, ∑ j, c j * (P j x * π j t).trace = 0 := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of w => simpa [hP, -MonoidAlgebra.of_apply] using h w
    | add a b ha hb => simp [add_mul, mul_add, Finset.sum_add_distrib, ha, hb]
    | smul r a ha => simp only [map_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, ha, mul_zero]
  have h2 : ∀ j, (∀ w, (π j w).trace = (π i w).trace) → ∀ x, (P j x).trace = (P i x).trace := fun j hj x => by
    induction x using MonoidAlgebra.induction_on with
    | of w => simpa [hP, -MonoidAlgebra.of_apply] using hj w
    | add a b ha hb => simp [ha, hb]
    | smul r a ha => simp [ha]
  have h3 : ∀ s : Finset ι, ∃ x, P i x = 1 ∧ ∀ j ∈ s, ¬ (∀ w, (π j w).trace = (π i w).trace) → P j x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert a s _ ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      by_cases ha : ∀ w, (π a w).trace = (π i w).trace
      · refine ⟨x, hx, fun j hj hn => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact (hn ha).elim
        · exact hx' j hj hn
      · obtain ⟨w, hw⟩ := not_forall.1 ha
        obtain ⟨y, hy, hy'⟩ := sep (P i) (P a) (hsu i) (hsu a) (hd i) (hd a) ⟨MonoidAlgebra.of K W w, by rwa [hP, hP]⟩
        refine ⟨x * y, by simp [hx, hy'], fun j hj hn => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [hy]
        · simp [hx' j hj hn]
  obtain ⟨x, hx, hx'⟩ := h3 Finset.univ
  obtain ⟨y, hy⟩ := hsu i ht.unit⁻¹.val
  have h4 := h1 (x * y)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => ∀ w, (π j w).trace = (π i w).trace] at h4
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ _) (fun j hj => by
    simp [hx' j (Finset.mem_univ _) (Finset.mem_filter.1 hj).2]), add_zero,
    Finset.sum_congr rfl (g := fun j => c j * (d i : K)) (fun j hj => by
      rw [← hP j t, ← map_mul, h2 j (Finset.mem_filter.1 hj).2, map_mul, map_mul, hx, hy, hP, one_mul, IsUnit.val_inv_mul]; simp), ← Finset.sum_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_right (Nat.cast_ne_zero.2 (by have := hd i; omega))
end PadicSections.G.FunctionFieldLanglands.MonoidCharacterIndependence
