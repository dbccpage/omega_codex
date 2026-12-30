import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.Approximation
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PullbackProperties

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotB

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]

def iterPush (σ : ConstantPreservingAut₃ K FY) : ℕ → (HDiv K FY →+ HDiv K FY)
  | 0 => AddMonoidHom.id _
  | i + 1 => (iterPush σ i).comp (HDiv.push σ)

theorem iterPush_apply (σ : ConstantPreservingAut₃ K FY) (i : ℕ) (D : HDiv K FY) :
    iterPush σ i D = (⇑(HDiv.push σ))^[i] D := by
  induction i generalizing D with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ← ih]; rfl

def DivisorNorm₂ (σ : ConstantPreservingAut₃ K FY) (h : ℕ) : HDiv K FY →+ HDiv K FY :=
  ∑ i ∈ Finset.range h, iterPush σ i

theorem divisorNorm_eq_sum_iterate_push (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (D : HDiv K FY) :
    DivisorNorm₂ σ h D = ∑ i ∈ Finset.range h, (⇑(HDiv.push σ))^[i] D := by
  unfold DivisorNorm₂
  rw [AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => iterPush_apply σ i D

theorem ring_pow_apply (τ : FY ≃+* FY) (n : ℕ) (x : FY) : (τ ^ n) x = (⇑τ)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (τ ^ n) (τ x) = _
    rw [ih, Function.iterate_succ_apply]

variable (hint : ∀ x : FY, IsIntegral F' x)

theorem push_vanish (σ : ConstantPreservingAut₃ K FY)
    (hs : ∀ c : F', σ.σ (algebraMap F' FY c) = algebraMap F' FY c) (p : HPlace K F' → Prop)
    (D : HDiv K FY) (hDv : ∀ W, p (res hint W) → D W = 0) :
    ∀ W, p (res hint W) → HDiv.push σ D W = 0 := by
  intro W hW
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push σ V = W := ⟨_, HPlace.push_inv σ W⟩
  rw [HDiv.push_apply]
  rw [res_push hint σ hs] at hW
  exact hDv V hW

theorem iter_vanish (σ : ConstantPreservingAut₃ K FY)
    (hs : ∀ c : F', σ.σ (algebraMap F' FY c) = algebraMap F' FY c) (p : HPlace K F' → Prop)
    (D : HDiv K FY) (hDv : ∀ W, p (res hint W) → D W = 0) (i : ℕ) :
    ∀ W, p (res hint W) → (⇑(HDiv.push σ))^[i] D W = 0 := by
  induction i generalizing D with
  | zero => exact hDv
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (push_vanish hint σ hs p D hDv)

theorem divisorNorm_eq_zero_of_eq_zero_above (σ : ConstantPreservingAut₃ K FY) (h : ℕ)
    (hs : ∀ c : F', σ.σ (algebraMap F' FY c) = algebraMap F' FY c) (p : HPlace K F' → Prop)
    (D : HDiv K FY) (hDv : ∀ W, p (res hint W) → D W = 0) :
    ∀ W, p (res hint W) → DivisorNorm₂ σ h D W = 0 := by
  intro W hW
  rw [divisorNorm_eq_sum_iterate_push, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => iter_vanish hint σ hs p D hDv i W hW

theorem iter_div (σ : ConstantPreservingAut₃ K FY) {u : FY} {D : HDiv K FY} (hD : IsDivOf K FY u D) (i : ℕ) :
    IsDivOf K FY ((⇑σ.σ)^[i] u) ((⇑(HDiv.push σ))^[i] D) := by
  induction i generalizing u D with
  | zero => exact hD
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (PadicSections.K.HyperellipticPrincipalDivisors.div_push σ hD)

theorem prod_div (σ : ConstantPreservingAut₃ K FY) (h : ℕ) {u : FY} {D : HDiv K FY} (hD : IsDivOf K FY u D) :
    IsDivOf K FY (∏ i ∈ Finset.range h, (⇑σ.σ)^[i] u) (DivisorNorm₂ σ h D) := by
  rw [divisorNorm_eq_sum_iterate_push]
  induction h with
  | zero => intro V t _; simp
  | succ h ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact PadicSections.K.HyperellipticPrincipalDivisors.div_mul ih (iter_div σ hD h)

theorem prod_fixed (τ : FY ≃+* FY) (h : ℕ) (hτ : τ ^ h = 1) (u : FY) (hu : u ≠ 0) :
    τ (∏ i ∈ Finset.range h, (⇑τ)^[i] u) = ∏ i ∈ Finset.range h, (⇑τ)^[i] u := by
  have hne : ∀ i, (⇑τ)^[i] u ≠ 0 := fun i => by
    induction i with
    | zero => exact hu
    | succ i ih => rw [Function.iterate_succ_apply']; exact (map_ne_zero τ).2 ih
  have hh : (⇑τ)^[h] u = u := by rw [← ring_pow_apply, hτ]; rfl
  rw [map_prod]
  apply mul_right_cancel₀ hu
  have e1 := Finset.prod_range_succ (fun i => (⇑τ)^[i] u) h
  have e2 := Finset.prod_range_succ' (fun i => (⇑τ)^[i] u) h
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at e2
  rw [hh] at e1
  rw [← e2, e1]

end YFixQuotB
end H
end PadicSections
