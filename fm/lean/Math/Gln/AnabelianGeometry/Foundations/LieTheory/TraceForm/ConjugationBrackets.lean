import Gln.AnabelianGeometry.Foundations.LieTheory.PadicLieAlgebra.TraceZeroNilpotent

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def endConj (g : M ≃ₗ[K] M) (x : Module.End K M) : Module.End K M :=
  (g : Module.End K M) * x * (g.symm : Module.End K M)

def bracketSet (A B : Set (Module.End K M)) : Set (Module.End K M) :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z = ⁅a, b⁆}

theorem endConj_inv (g : M ≃ₗ[K] M) :
    (g.symm : Module.End K M) * (g : Module.End K M) = 1 :=
  LinearMap.ext fun m => g.symm_apply_apply m

theorem endConj_inv' (g : M ≃ₗ[K] M) :
    (g : Module.End K M) * (g.symm : Module.End K M) = 1 :=
  LinearMap.ext fun m => g.apply_symm_apply m

theorem endConj_mul (g : M ≃ₗ[K] M) (x y : Module.End K M) :
    endConj g (x * y) = endConj g x * endConj g y := by
  unfold endConj
  calc (g : Module.End K M) * (x * y) * (g.symm : Module.End K M)
      = (g : Module.End K M) * x * ((g.symm : Module.End K M) * (g : Module.End K M)) * y *
          (g.symm : Module.End K M) := by rw [endConj_inv]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem endConj_sub (g : M ≃ₗ[K] M) (x y : Module.End K M) :
    endConj g (x - y) = endConj g x - endConj g y := by
  unfold endConj; rw [mul_sub, sub_mul]

theorem endConj_add (g : M ≃ₗ[K] M) (x y : Module.End K M) :
    endConj g (x + y) = endConj g x + endConj g y := by
  unfold endConj; rw [mul_add, add_mul]

theorem endConj_smul (g : M ≃ₗ[K] M) (c : K) (x : Module.End K M) :
    endConj g (c • x) = c • endConj g x := by
  unfold endConj; rw [mul_smul_comm, smul_mul_assoc]

theorem endConj_zero (g : M ≃ₗ[K] M) : endConj g (0 : Module.End K M) = 0 := by
  unfold endConj; rw [mul_zero, zero_mul]

theorem endConj_lie (g : M ≃ₗ[K] M) (x y : Module.End K M) :
    endConj g ⁅x, y⁆ = ⁅endConj g x, endConj g y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, endConj_sub, endConj_mul, endConj_mul]

theorem endConj_endConj_symm (g : M ≃ₗ[K] M) (y : Module.End K M) :
    endConj g (endConj g.symm y) = y := by
  unfold endConj
  rw [LinearEquiv.symm_symm]
  calc (g : Module.End K M) * ((g.symm : Module.End K M) * y * (g : Module.End K M)) *
        (g.symm : Module.End K M)
      = ((g : Module.End K M) * (g.symm : Module.End K M)) * y *
        ((g : Module.End K M) * (g.symm : Module.End K M)) := by simp only [mul_assoc]
    _ = y := by rw [endConj_inv', one_mul, mul_one]

theorem trace_end_mul_comm (f g : Module.End K M) : trace K M (f * g) = trace K M (g * f) :=
  LinearMap.trace_mul_comm (R := K) f g

theorem trace_endConj_mul (g : M ≃ₗ[K] M) (x y : Module.End K M) :
    trace K M (endConj g x * y) = trace K M (x * endConj g.symm y) := by
  unfold endConj
  rw [LinearEquiv.symm_symm]
  calc trace K M ((g : Module.End K M) * x * (g.symm : Module.End K M) * y)
      = trace K M ((g : Module.End K M) * (x * (g.symm : Module.End K M) * y)) := by
        simp only [mul_assoc]
    _ = trace K M (x * (g.symm : Module.End K M) * y * (g : Module.End K M)) := trace_end_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

theorem trace_lie_mul_eq_zero_of_commute (x w T : Module.End K M) (hT : Commute T w) :
    trace K M (⁅x, w⁆ * T) = 0 := by
  rw [Ring.lie_def, sub_mul, map_sub]
  have : trace K M (w * x * T) = trace K M (x * w * T) := by
    calc trace K M (w * x * T) = trace K M (w * (x * T)) := by rw [mul_assoc]
      _ = trace K M (x * T * w) := trace_end_mul_comm _ _
      _ = trace K M (x * w * T) := by rw [mul_assoc, hT.eq, ← mul_assoc]
  rw [this, sub_self]

theorem trace_lie_mul_eq_trace_mul_lie₂ (a x y : Module.End K M) :
    trace K M (⁅a, x⁆ * y) = trace K M (x * ⁅y, a⁆) := by
  rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, map_sub, map_sub, mul_assoc a, trace_end_mul_comm a]
  simp only [mul_assoc]

theorem trace_mul_eq_zero_of_mem_span_lie (S : Set (Module.End K M)) (T : Module.End K M)
    (hS : ∀ z ∈ S, ∃ x w : Module.End K M, z = ⁅x, w⁆ ∧ Commute T w) :
    ∀ z ∈ Submodule.span K S, trace K M (z * T) = 0 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨x, w, rfl, hw⟩ := hS z hz; exact trace_lie_mul_eq_zero_of_commute x w T hw
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]

theorem bracketSet_span_le (L : LieSubalgebra K (Module.End K M)) (A B : Set (Module.End K M))
    (hA : ∀ x ∈ A, x ∈ L) (hB : ∀ x ∈ B, x ∈ L) :
    ∀ z ∈ Submodule.span K (bracketSet A B), z ∈ L := by
  intro z hz
  have : Submodule.span K (bracketSet A B) ≤ L.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact L.lie_mem (hA a ha) (hB b hb)
  exact this hz

theorem bracketSet_span_ideal (L : Set (Module.End K M)) (A B : Set (Module.End K M))
    (hA : ∀ a ∈ L, ∀ x ∈ A, ⁅a, x⁆ ∈ A) (hB : ∀ a ∈ L, ∀ x ∈ B, ⁅a, x⁆ ∈ B) :
    ∀ a ∈ L, ∀ z ∈ Submodule.span K (bracketSet A B), ⁅a, z⁆ ∈ Submodule.span K (bracketSet A B) := by
  intro a ha z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, hb, c, hc, rfl⟩ := hz
    rw [leibniz_lie]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, hA a ha b hb, c, hc, rfl⟩)
      (Submodule.subset_span ⟨b, hb, _, hB a ha c hc, rfl⟩)
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ c hx

theorem endConj_mem_span_bracketSet (g : M ≃ₗ[K] M) (A B : Set (Module.End K M))
    (hA : ∀ x ∈ A, endConj g x ∈ A) (hB : ∀ x ∈ B, endConj g x ∈ B) :
    ∀ z ∈ Submodule.span K (bracketSet A B), endConj g z ∈ Submodule.span K (bracketSet A B) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, hb, c, hc, rfl⟩ := hz
    rw [endConj_lie]
    exact Submodule.subset_span ⟨_, hA b hb, _, hB c hc, rfl⟩
  | zero => rw [endConj_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [endConj_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [endConj_smul]; exact Submodule.smul_mem _ c hx

end Hzk
end G
end PadicSections
