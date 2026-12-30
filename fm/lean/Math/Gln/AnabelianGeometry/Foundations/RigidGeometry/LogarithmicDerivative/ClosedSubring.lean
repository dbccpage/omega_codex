import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.PolarPartCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] [NormOneClass S]

theorem laurent_coeff_deriv (L : Lr r S K) (x : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (L.de x) j n = ((n + 1 : ℤ) : S) * L.co x j (n + 1) := by
  have : IsUltrametricDist S := L.ul.1
  have hb : ∀ j (i : ℤ), ‖((i + 1 : ℤ) : S) * L.co x j (i + 1)‖ ≤ ‖L.co x j (i + 1)‖ := fun j i =>
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one S _))
  have hex : ∃ y, L.co y = fun j (i : ℤ) => ((i + 1 : ℤ) : S) * L.co x j (i + 1) := by
    rw [L.rg]
    refine ⟨⟨‖x‖, fun j i => (hb j i).trans (((L.nr x ‖x‖ (norm_nonneg _)).mp le_rfl) j (i + 1))⟩, fun j => ?_⟩
    have ht := (((L.rg (L.co x)).mp ⟨x, rfl⟩).2 j).comp (tendsto_atBot_add_const_right atBot (1 : ℤ) tendsto_id)
    rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
    exact squeeze_zero (fun i => norm_nonneg _) (fun i => hb j i) ht
  have := Classical.epsilon_spec hex
  unfold Lr.de Lr.of
  rw [this]
end

section
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormOneClass S] {D : PolarGapData r O}
theorem deriv_mem_B (C : PolarGapLaurentChart D S K) (x : K) (hx : x ∈ C.B) : C.de x ∈ C.B := by
  have h0 := ((C.ft x).2.1).mp hx
  refine ((C.ft (C.de x)).2.1).mpr ?_
  funext p
  show C.co (C.de x) p.1 (-((p.2 : ℤ) + 1)) = 0
  rw [laurent_coeff_deriv]
  rcases p with ⟨j, _ | m⟩
  · simp
  · have := congrFun h0 (j, m)
    have e : (-(((m + 1 : ℕ) : ℤ) + 1) + 1) = -((m : ℤ) + 1) := by push_cast; ring
    rw [e]
    simp only [po] at this
    rw [this]; simp
theorem laurent_deriv_const (C : PolarGapLaurentChart D S K) (s : S) : C.de (C.c s) = 0 := by
  have h : ∀ j i, ‖C.co (C.de (C.c s)) j i‖ ≤ 0 := by
    intro j i
    rw [laurent_coeff_deriv, C.cs]
    by_cases hi : i + 1 = 0
    · rw [hi]; simp
    · rw [if_neg hi, mul_zero, norm_zero]
  exact norm_le_zero_iff.mp ((C.nr _ 0 le_rfl).mpr h)
omit [NormOneClass S] in
theorem isClosed_A_of_ck (C : PolarGapLaurentChart D S K) : IsClosed (C.A : Set K) := by
  have hc : Continuous C.a := AddMonoidHomClass.continuous_of_bound C.a 1 (fun x => by simpa using (C.sp x).2.1)
  have : (C.A : Set K) = {x | C.a x = x} := by ext x; exact (C.sp x).2.2.2.1
  rw [this]; exact isClosed_eq hc continuous_id
end
end PadicSections.G.LocalCurveModels
