import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.PrimitivePolynomials

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

def IsMulStable {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) : Prop :=
  ∀ m ∈ M, (fun c => X.Dt.y * m c) ∈ M

theorem Dy_mul_mem_of_isMulStable {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M)
    (D : Polynomial X.Wk) (m : Fin n → X.A) (hm : m ∈ M) : (fun c => X.EvalAtCoordinate D * m c) ∈ M := by
  induction D using Polynomial.induction_on with
  | C a =>
    have : (fun c => X.EvalAtCoordinate (Polynomial.C a) * m c) = a • m := by
      funext c
      simp [Dy_C_eq_algebraMap, Algebra.smul_def]
    rw [this]
    exact M.smul_mem a hm
  | add P Q hP hQ =>
    have : (fun c => X.EvalAtCoordinate (P + Q) * m c) = (fun c => X.EvalAtCoordinate P * m c) + (fun c => X.EvalAtCoordinate Q * m c) := by
      funext c
      simp [Dy_map_add, add_mul]
    rw [this]
    exact M.add_mem hP hQ
  | monomial j a ih =>
    have : (fun c => X.EvalAtCoordinate (Polynomial.C a * Polynomial.X ^ (j + 1)) * m c) =
        (fun c => X.Dt.y * (fun c => X.EvalAtCoordinate (Polynomial.C a * Polynomial.X ^ j) * m c) c) := by
      funext c
      simp only [Dy_map_mul, Dy_map_pow, Dy_X_eq_y, pow_succ]
      ring
    rw [this]
    exact hM _ ih

def PolynomialSaturation {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M) :
    Submodule X.Wk (Fin n → X.A) where
  carrier := {x | ∃ D, X.NzP D ∧ (fun c => X.EvalAtCoordinate D * x c) ∈ M}
  zero_mem' := ⟨1, ⟨0, by simp⟩, by
    have : (fun c : Fin n => X.EvalAtCoordinate 1 * (0 : Fin n → X.A) c) = 0 := by funext c; simp
    rw [this]; exact M.zero_mem⟩
  add_mem' := by
    rintro x x' ⟨D, hD, hx⟩ ⟨E, hE, hx'⟩
    refine ⟨D * E, ExpandPowerDivisibility.exists_isUnit_coeff_mul D E hD hE, ?_⟩
    have h1 := Dy_mul_mem_of_isMulStable X M hM E _ hx
    have h2 := Dy_mul_mem_of_isMulStable X M hM D _ hx'
    have : (fun c => X.EvalAtCoordinate (D * E) * (x + x') c) =
        (fun c => X.EvalAtCoordinate E * (fun c => X.EvalAtCoordinate D * x c) c) +
          (fun c => X.EvalAtCoordinate D * (fun c => X.EvalAtCoordinate E * x' c) c) := by
      funext c
      simp only [Dy_map_mul, Pi.add_apply]
      ring
    rw [this]
    exact M.add_mem h1 h2
  smul_mem' := by
    rintro a x ⟨D, hD, hx⟩
    refine ⟨D, hD, ?_⟩
    have : (fun c => X.EvalAtCoordinate D * (a • x) c) = a • (fun c => X.EvalAtCoordinate D * x c) := by
      funext c
      simp only [Pi.smul_apply, Algebra.smul_def]
      ring
    rw [this]
    exact M.smul_mem a hx

theorem mem_polynomialSaturation_iff {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M)
    (x : Fin n → X.A) : x ∈ X.PolynomialSaturation M hM ↔ ∃ D, X.NzP D ∧ (fun c => X.EvalAtCoordinate D * x c) ∈ M :=
  Iff.rfl

theorem le_polynomialSaturation {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M) :
    M ≤ X.PolynomialSaturation M hM := by
  intro x hx
  exact ⟨1, ⟨0, by simp⟩, by simpa [Dy_map_one] using hx⟩

theorem isMulStable_sat {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M) :
    X.IsMulStable (X.PolynomialSaturation M hM) := by
  rintro x ⟨D, hD, hx⟩
  refine ⟨D, hD, ?_⟩
  have := hM _ hx
  convert this using 2 with c
  ring

theorem polynomialSaturation_sat {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M)
    (x : Fin n → X.A) (D : Polynomial X.Wk) (hD : X.NzP D)
    (hx : (fun c => X.EvalAtCoordinate D * x c) ∈ X.PolynomialSaturation M hM) : x ∈ X.PolynomialSaturation M hM := by
  obtain ⟨E, hE, h⟩ := hx
  refine ⟨E * D, ExpandPowerDivisibility.exists_isUnit_coeff_mul E D hE hD, ?_⟩
  convert h using 2 with c
  rw [Dy_map_mul]
  ring

theorem Dy_mul_mem_polynomialSaturation {n : ℕ} (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M)
    (D : Polynomial X.Wk) (x : Fin n → X.A) (hx : x ∈ X.PolynomialSaturation M hM) :
    (fun c => X.EvalAtCoordinate D * x c) ∈ X.PolynomialSaturation M hM :=
  Dy_mul_mem_of_isMulStable X _ (isMulStable_sat X M hM) D x hx

end FrobeniusLevelData
end Hzk
end G
end PadicSections
