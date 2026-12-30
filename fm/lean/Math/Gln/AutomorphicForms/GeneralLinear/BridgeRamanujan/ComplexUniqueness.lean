import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.ComplexBoxes

open Filter Topology

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.ComplexFieldUniqueness

abbrev D : Type := QuadraticAlgebra ℚ (-1) 0

variable {C : Type} [CommRing C] [TopologicalSpace C] {c : Fin 2 → C}

theorem alg (h : IsRing C) : Nonempty (Algebra ℚ C) :=
  ⟨(IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom C) fun ⟨y, hy⟩ => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero hy))
    obtain ⟨z, hz⟩ := h.unit m
    have u : IsUnit ((y.natAbs : ℕ) : C) := by
      rw [hm]
      exact .of_mul_eq_one z ((nat_eq (R := C) (m + 1)) ▸ hz)
    show IsUnit (y : C)
    rcases Int.natAbs_eq y with e | e <;> rw [e]
    · rwa [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast]
      exact u.neg).toAlgebra⟩

theorem ex (h : IsComplex c) : ∃ j : D →+* C, DenseRange j ∧ ∀ S, S ∈ comap j (𝓝 0) ↔ ∃ N : ℕ, ∀ x : D, N * |x.re| ≤ 1 ∧ N * |x.im| ≤ 1 → x ∈ S := by
  obtain ⟨_⟩ := alg h.toIsRing
  have sq : c 1 * c 1 = -1 := h.sq
  have one : c 0 = 1 := h.one
  have : Nontrivial C := ⟨1, 0, h.ne⟩
  let j : D →ₐ[ℚ] C := QuadraticAlgebra.lift ⟨c 1, by simp [sq]⟩
  have hj : ∀ x : D, j x = ∑ i, ![x.re, x.im] i • c i := fun x => by
    rw [Fin.sum_univ_two, one]
    rfl
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun x hx => by
    have e : algebraMap ℚ C (x.re * x.re + x.im * x.im) = 0 := by
      rw [hj, Fin.sum_univ_two, one, Algebra.smul_def, Algebra.smul_def] at hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      rw [map_add, map_mul, map_mul]
      linear_combination (algebraMap ℚ C x.re - algebraMap ℚ C x.im * c 1) * hx + algebraMap ℚ C x.im ^ 2 * sq
    have e' := (map_eq_zero_iff _ (algebraMap ℚ C).injective).1 e
    exact QuadraticAlgebra.ext (by simpa using (mul_self_add_mul_self_eq_zero.1 e').1) (by simpa using (mul_self_add_mul_self_eq_zero.1 e').2)
  have box : ∀ N y, Box c N y ↔ ∃ x : D, (N * |x.re| ≤ 1 ∧ N * |x.im| ≤ 1) ∧ j x = y := fun N y => by
    rw [ComplexFieldCharacterization.box_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p 0, p 1⟩, ⟨hp 0, hp 1⟩, by rw [hj, Fin.sum_univ_two, Fin.sum_univ_two]; rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨![x.re, x.im], Fin.forall_fin_two.2 ⟨hx.1, hx.2⟩, hj x⟩
  refine ⟨j.toRingHom, h.dense.mono fun y hy => ?_, fun S => ?_⟩
  · obtain ⟨x, -, e⟩ := (box 0 y).1 hy
    exact ⟨x, e⟩
  · have := h.nhds (j '' S)
    constructor
    · rintro ⟨U, hU, k⟩
      obtain ⟨N, hN⟩ := this.1 ⟨U, hU, fun y hy hb => by
        obtain ⟨x, -, rfl⟩ := (box 0 y).1 hb
        exact ⟨x, k hy, rfl⟩⟩
      exact ⟨N, fun x hx => inj.mem_set_image.1 (hN _ ((box N _).2 ⟨x, hx, rfl⟩))⟩
    · rintro ⟨N, hN⟩
      obtain ⟨U, hU, k⟩ := this.2 ⟨N, fun y hb => by
        obtain ⟨x, hx, rfl⟩ := (box N y).1 hb
        exact ⟨x, hN x hx, rfl⟩⟩
      exact ⟨U, hU, fun x hx => inj.mem_set_image.1 (k _ hx ((box 0 _).2 ⟨x, by simp, rfl⟩))⟩

theorem pf (uq : RamanujanBridge.St_uniq) (cx : RamanujanBridge.ComplexNumbersModel) : RamanujanBridge.ComplexNumbersUnique := by
  intro C _ _ c h
  obtain ⟨j, d, n⟩ := ex h
  obtain ⟨j', d', n'⟩ := ex cx.1
  obtain ⟨Φ, hΦ, -⟩ := uq D C ℂ j j' h.toIsTop cx.1.toIsTop d d' (Filter.ext fun S => (n S).trans (n' S).symm)
  exact ⟨Φ, hΦ⟩

theorem main : RamanujanBridge.St_uniq → RamanujanBridge.ComplexNumbersModel → RamanujanBridge.ComplexNumbersUnique := pf

end GeneralLinearForms.RamanujanBridge.ComplexFieldUniqueness
