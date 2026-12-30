import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.FrobeniusDivisor
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.VanishingRiemannRochSpace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace DivisorShiftDimension
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem order_ge_congr {x : B.HPlace k L} {f : L} {a b : ℤ} (h : Og x f a) (hab : a = b) : Og x f b := hab ▸ h

theorem order_ge_inv_of_isDivOf (f : L) (hf : f ≠ 0) (P : B.HDiv k L) (hP : B.IsDivOf k L f P) (x : B.HPlace k L) :
    Og x f⁻¹ (-(P x)) := by
  intro t ht
  rw [map_inv₀, hP x t ht, zpow_neg]

theorem finrank_shift (f : L) (hf : f ≠ 0) (P : B.HDiv k L) (hP : B.IsDivOf k L f P) (D : B.HDiv k L) :
    Module.finrank k (B.LSp (D + P)) = Module.finrank k (B.LSp D) := by
  have hA : ∀ g ∈ B.LSp (D + P), LinearMap.mulLeft k f g ∈ B.LSp D := by
    intro g hg
    rw [OrderBoundMultiplication.mem_riemannRochSpace_iff_forall_order_ge] at hg ⊢
    intro x
    exact order_ge_congr (OrderBoundMultiplication.orderGe_mul (fun t ht => le_of_eq (hP x t ht)) (hg x))
      (by simp only [Finsupp.add_apply]; ring)
  have hB : ∀ g ∈ B.LSp D, LinearMap.mulLeft k f⁻¹ g ∈ B.LSp (D + P) := by
    intro g hg
    rw [OrderBoundMultiplication.mem_riemannRochSpace_iff_forall_order_ge] at hg ⊢
    intro x
    exact order_ge_congr (OrderBoundMultiplication.orderGe_mul (order_ge_inv_of_isDivOf f hf P hP x) (hg x))
      (by simp only [Finsupp.add_apply]; ring)
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinear ((LinearMap.mulLeft k f).restrict hA)
    ((LinearMap.mulLeft k f⁻¹).restrict hB) ?_ ?_)
  · ext g; simp [mul_inv_cancel_left₀ hf]
  · ext g; simp [inv_mul_cancel_left₀ hf]

theorem deg_eq_zero_of_isDivOf {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k} (hW : WeilDifferentialData k L g K0 om)
    (f : L) (hf : f ≠ 0) (P : B.HDiv k L) (hP : B.IsDivOf k L f P) : P.deg = 0 := by
  have h0 := hW.2.2.2.2.2.2.2 0
  have h1 := hW.2.2.2.2.2.2.2 P
  have e1 := finrank_shift f hf P hP 0
  have e2 := finrank_shift f hf P hP (K0 - P)
  rw [zero_add] at e1
  rw [sub_add_cancel] at e2
  rw [e1, ← e2] at h1
  rw [sub_zero] at h0
  have hd0 : (0 : B.HDiv k L).deg = 0 := by simp [B.HDiv.deg]
  rw [hd0] at h0
  linarith

end DivisorShiftDimension
end G
end PadicSections
