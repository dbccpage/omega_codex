import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.ThetaStability
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.AscendingChain

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial PsiSemilinearData

variable (X : FrobeniusLevelData)

def TwistUnitInv (x0 : Fin X.t → ℕ) : X.A := ↑(twistUnit_unit X x0).unit⁻¹

def IsSaturated {n : ℕ} (N : Submodule X.Wk (Fin n → X.A)) : Prop :=
  ∀ (x : Fin n → X.A) (D : Polynomial X.Wk), X.NzP D → (fun c => X.EvalAtCoordinate D * x c) ∈ N → x ∈ N

def TwistedFrobeniusSpan {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : Submodule X.Wk (Fin n → X.A)) :
    Submodule X.Wk (Fin n → X.A) :=
  Submodule.span X.Wk {v | ∃ P : Polynomial X.Wk, ∃ w ∈ N,
    v = fun c => X.EvalAtCoordinate P * (X.TwistUnitInv x0 * X.Dt.si^[n0] (w c))}

theorem isMulStable_twistedFrobeniusSpan {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : Submodule X.Wk (Fin n → X.A)) :
    X.IsMulStable (X.TwistedFrobeniusSpan n0 x0 N) := by
  intro m hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, w, hw, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨Polynomial.X * P, w, hw, ?_⟩
    funext c
    rw [Dy_map_mul, Dy_X_eq_y, mul_assoc]
  | zero =>
    have : (fun c => X.Dt.y * (0 : Fin n → X.A) c) = 0 := by funext c; simp
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun c => X.Dt.y * (x + y) c) = (fun c => X.Dt.y * x c) + (fun c => X.Dt.y * y c) := by
      funext c; simp [mul_add]
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : (fun c => X.Dt.y * (a • x) c) = a • (fun c => X.Dt.y * x c) := by
      funext c
      simp only [Pi.smul_apply, Algebra.smul_def]
      ring
    rw [this]
    exact Submodule.smul_mem _ a hx

def SaturatedFrobeniusSpan {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : Submodule X.Wk (Fin n → X.A)) :
    Submodule X.Wk (Fin n → X.A) :=
  X.PolynomialSaturation (X.TwistedFrobeniusSpan n0 x0 N) (isMulStable_twistedFrobeniusSpan X n0 x0 N)

theorem saturatedFrobeniusSpan_mono {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (N N' : Submodule X.Wk (Fin n → X.A))
    (h : N ≤ N') : X.SaturatedFrobeniusSpan n0 x0 N ≤ X.SaturatedFrobeniusSpan n0 x0 N' := by
  rintro x ⟨D, hD, hx⟩
  refine ⟨D, hD, Submodule.span_mono ?_ hx⟩
  rintro v ⟨P, w, hw, rfl⟩
  exact ⟨P, w, h hw, rfl⟩

theorem isMulStable_saturatedFrobeniusSpan {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : Submodule X.Wk (Fin n → X.A)) :
    X.IsMulStable (X.SaturatedFrobeniusSpan n0 x0 N) :=
  isMulStable_sat X _ _

theorem saturatedFrobeniusSpan_sat {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : Submodule X.Wk (Fin n → X.A)) :
    X.IsSaturated (X.SaturatedFrobeniusSpan n0 x0 N) :=
  fun x D hD hx => polynomialSaturation_sat X _ _ x D hD hx

theorem psi_iter_zero (N : ℕ) : (psi X.Dt)^[N] 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, psi_frobeniusLevel_zero, ih]

theorem theta_mem_of_mem_twistedFrobeniusSpan (hX : X.IsFrobeniusLevelData) {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ)
    (N : Submodule X.Wk (Fin n → X.A)) (hN : X.IsMulStable N) (x : Fin n → X.A)
    (hx : x ∈ X.TwistedFrobeniusSpan n0 x0 N) : (fun c => X.ThetaOperator₂ n0 x0 0 (x c)) ∈ N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, w, hw, rfl⟩ := hx
    obtain ⟨Q, hQ⟩ := poly_iter X hX n0 P
    have : (fun c => X.ThetaOperator₂ n0 x0 0 (X.EvalAtCoordinate P * (X.TwistUnitInv x0 * X.Dt.si^[n0] (w c)))) =
        fun c => X.EvalAtCoordinate Q * w c := by
      funext c
      have e : X.EvalAtCoordinate P * (X.TwistUnitInv x0 * X.Dt.si^[n0] (w c)) =
          X.TwistUnitInv x0 * (X.Dt.si^[n0] (w c) * X.EvalAtCoordinate P) := by ring
      rw [e, thetaOperator_zero_eq_iterate_psi_twistUnit_mul, ← mul_assoc, TwistUnitInv, IsUnit.mul_val_inv, one_mul, psi_iterate_si_iterate_mul, hQ,
        mul_comm]
    rw [this]
    exact Dy_mul_mem_of_isMulStable X N hN Q w hw
  | zero =>
    have : (fun c => X.ThetaOperator₂ n0 x0 0 ((0 : Fin n → X.A) c)) = 0 := by
      funext c
      simp [thetaOperator_zero_eq_iterate_psi_twistUnit_mul, psi_iter_zero]
    rw [this]
    exact N.zero_mem
  | add x y _ _ hx hy =>
    have : (fun c => X.ThetaOperator₂ n0 x0 0 ((x + y) c)) =
        (fun c => X.ThetaOperator₂ n0 x0 0 (x c)) + (fun c => X.ThetaOperator₂ n0 x0 0 (y c)) := by
      funext c
      simp [thetaOperator_zero_add]
    rw [this]
    exact N.add_mem hx hy
  | smul a x _ hx =>
    have : (fun c => X.ThetaOperator₂ n0 x0 0 ((a • x) c)) = a • (fun c => X.ThetaOperator₂ n0 x0 0 (x c)) := by
      funext c
      simp only [Pi.smul_apply, Algebra.smul_def]
      exact theta_zero_algebraMap_mul X hX n0 x0 a (x c)
    rw [this]
    exact N.smul_mem a hx

end FrobeniusLevelData
end Hzk
end G
end PadicSections
