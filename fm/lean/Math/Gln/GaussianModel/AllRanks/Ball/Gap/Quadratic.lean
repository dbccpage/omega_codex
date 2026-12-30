import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Grand.Ball.Gap
variable {Γ : Type*} [AddCommGroup Γ] {p q : Γ → ℝ}

def IsQuad (q : Γ → ℝ) : Prop := ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b

theorem isQuad_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Λ : Γ →+ E) : IsQuad fun a => ‖Λ a‖ ^ 2 := fun a b => by
  simp only [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring

namespace IsQuad
variable (h : IsQuad q)
include h

theorem add (k : IsQuad p) : IsQuad fun a => q a + p a := fun a b => by linarith [h a b, k a b]
theorem sub (k : IsQuad p) : IsQuad fun a => q a - p a := fun a b => by linarith [h a b, k a b]
theorem zero : q 0 = 0 := by have := h 0 0; rw [add_zero, sub_zero] at this; linarith

def polar (a : Γ) : Γ →+ ℝ := .mk' (fun b => (q (a + b) - q a - q b) / 2) fun b c => by
  have x := h (a + b) c
  have y := h a (b - c)
  have z := h (a + c) b
  rw [← add_sub_assoc, sub_sub_eq_add_sub] at y
  rw [add_right_comm] at z
  rw [← add_assoc]; linarith [h b c]

theorem map_add (a b) : q (a + b) = q a + 2 * h.polar a b + q b := by simp only [polar, AddMonoidHom.mk'_apply]; ring
theorem symm (a b) : h.polar a b = h.polar b a := by linarith [h.map_add a b, h.map_add b a, congrArg q (add_comm a b)]
theorem polar_self (a) : h.polar a a = q a := by have := h a a; rw [sub_self, h.zero, h.map_add] at this; linarith
theorem zsmul (k : ℤ) (a) : q (k • a) = k ^ 2 * q a := by rw [← h.polar_self, map_zsmul, h.symm, map_zsmul, h.polar_self]; simp [sq, mul_assoc]
theorem nsmul (k : ℕ) (a) : q (k • a) = k ^ 2 * q a := by simpa using h.zsmul k a

variable (pos : ∀ a, 0 ≤ q a)
include pos

theorem sub_le (a b) : q (a - b) ≤ 2 * q a + 2 * q b := by linarith [h a b, pos (a + b)]

theorem cauchy (a b) : h.polar a b ^ 2 ≤ q a * q b := by
  have := discrim_le_zero (a := q b) (b := 2 * h.polar a b) (c := q a) fun t =>
    Rat.denseRange_cast.induction_on t (isClosed_le (by fun_prop) (by fun_prop)) fun t => by
      have := pos (t.den • a + t.num • b)
      rw [h.map_add, h.nsmul, h.zsmul, map_zsmul, h.symm, map_nsmul, h.symm, zsmul_eq_mul, nsmul_eq_mul] at this
      refine (div_nonneg this (sq_nonneg (t.den : ℝ))).trans_eq ?_
      rw [Rat.cast_def]; field_simp; ring
  unfold discrim at this; linarith

theorem add_null {a} (z : q a = 0) (b) : q (a + b) = q b := by
  have : h.polar a b = 0 := by simpa [z] using h.cauchy pos a b
  simp [h.map_add, z, this]

theorem exists_squares {S : Set Γ} (f : S.Finite) : ∃ (m : ℕ) (Λ : Γ →+ EuclideanSpace ℝ (Fin m)), (∀ a, ‖Λ a‖ ^ 2 ≤ q a) ∧ ∀ a ∈ S, q a ≤ ‖Λ a‖ ^ 2 := by
  suffices ∃ (m : ℕ) (l : Fin m → Γ →+ ℝ), (∀ a, ∑ i, l i a ^ 2 ≤ q a) ∧ ∀ a ∈ S, q a ≤ ∑ i, l i a ^ 2 by
    obtain ⟨m, l, e⟩ := this
    exact ⟨m, .mk' (fun a => WithLp.toLp 2 (l · a)) fun a b => by ext; simp, by simpa [EuclideanSpace.norm_sq_eq] using e⟩
  induction S, f using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, by simpa, by simp⟩
  | @insert s S _ _ ih =>
    obtain ⟨m, l, le, ge⟩ := ih
    have k : IsQuad fun a => q a - ∑ i, l i a ^ 2 := h.sub fun a b => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, _root_.map_add, map_sub]; exact Finset.sum_congr rfl fun _ _ => by ring
    have le (a) := sub_nonneg.2 (le a)
    refine ⟨m + 1, Fin.cons ((√(q s - ∑ i, l i s ^ 2))⁻¹ • k.polar s) l, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, AddMonoidHom.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (le s), Set.forall_mem_insert]
    refine ⟨fun a => le_sub_iff_add_le.1 (inv_mul_le_of_le_mul₀ (le s) (le a) (k.cauchy le s a)), ?_,
      fun a m => le_add_of_nonneg_of_le (mul_nonneg (inv_nonneg.2 (le s)) (sq_nonneg _)) (ge a m)⟩
    rw [k.polar_self, sq (_ - _), ← mul_assoc, inv_mul_mul_self, sub_add_cancel]

end IsQuad

theorem exists_spanning {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Γ →+ E) :
    ∃ (ℓ : ℕ) (Λ' : Γ →+ EuclideanSpace ℝ (Fin ℓ)), (∀ a, ‖Λ' a‖ = ‖Λ a‖) ∧ ∀ x, (∀ a, inner ℝ (Λ' a) x = 0) → x = 0 := by
  let V := Submodule.span ℝ (Set.range Λ)
  let e := (stdOrthonormalBasis ℝ V).repr
  refine ⟨_, e.toLinearMap.toAddMonoidHom.comp (Λ.codRestrict V fun a => Submodule.subset_span ⟨a, rfl⟩), fun a => e.norm_map _, fun x h => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  have : V ≤ (ℝ ∙ x.1)ᗮ := Submodule.span_le.2 <| Set.range_subset_iff.2 fun a =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 ((e.inner_map_map ⟨Λ a, Submodule.subset_span ⟨a, rfl⟩⟩ x).symm.trans (h a))
  simpa [Submodule.mem_orthogonal_singleton_iff_inner_left] using this x.2

end Grand.Ball.Gap
