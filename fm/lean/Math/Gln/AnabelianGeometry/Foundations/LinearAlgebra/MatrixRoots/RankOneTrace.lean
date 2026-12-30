import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace TracePowerCommute

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem foldl_eq (M : Model W p Sg) (κ : ℕ) (u : List Sg) (B : Module.End (PowerQuotientRing W p κ) (M.A κ)) :
    u.foldl (fun B d => M.T d κ * B) B = M.ModelWordOperator κ u * B := by
  induction u generalizing B with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih =>
    simp only [List.foldl_cons, Model.ModelWordOperator]
    rw [ih, ih (M.T d κ * 1), mul_one, mul_assoc]

theorem tw_nil (M : Model W p Sg) (κ : ℕ) : M.ModelWordOperator κ [] = 1 := rfl

theorem tw_cons (M : Model W p Sg) (κ : ℕ) (d : Sg) (u : List Sg) :
    M.ModelWordOperator κ (d :: u) = M.ModelWordOperator κ u * M.T d κ := by
  simp only [Model.ModelWordOperator, List.foldl_cons]
  rw [foldl_eq, mul_one]
  rfl

theorem tw_append (M : Model W p Sg) (κ : ℕ) (a b : List Sg) :
    M.ModelWordOperator κ (a ++ b) = M.ModelWordOperator κ b * M.ModelWordOperator κ a := by
  simp only [Model.ModelWordOperator, List.foldl_append]
  rw [foldl_eq]
  rfl

theorem tw_L (M : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ M.L κ, M.ModelWordOperator κ u x ∈ M.L κ := by
  induction u with
  | nil => intro x hx; simpa [tw_nil] using hx
  | cons d u ih =>
    intro x hx
    rw [tw_cons, Module.End.mul_apply]
    exact ih _ (hT d κ x hx)

theorem tw_pow_L (M : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ)
    (u : List Sg) (m : ℕ) : ∀ x ∈ M.L κ, (M.ModelWordOperator κ u ^ m) x ∈ M.L κ := by
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih =>
    intro x hx
    rw [pow_succ', Module.End.mul_apply]
    exact tw_L M hT κ u _ (ih x hx)

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]

theorem restrict_pow_apply (f : Module.End R N) (L : Submodule R N) (h1 : ∀ x ∈ L, f x ∈ L)
    (m : ℕ) (y : L) : (((f.restrict h1) ^ m) y : N) = (f ^ m) y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
      LinearMap.coe_restrict_apply, ih]

theorem restrict_pow (f : Module.End R N) (L : Submodule R N) (h1 : ∀ x ∈ L, f x ∈ L) (m : ℕ)
    (h2 : ∀ x ∈ L, (f ^ m) x ∈ L) : (f ^ m).restrict h2 = (f.restrict h1) ^ m := by
  ext y
  rw [LinearMap.coe_restrict_apply, restrict_pow_apply]

theorem pow_succ_comm (P Q : Module.End R N) (m : ℕ) :
    (P * Q) ^ (m + 1) = P * (Q * P) ^ m * Q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]

theorem trace_pow_comm [Module.Free R N] [Module.Finite R N] (P Q : Module.End R N) (m : ℕ) :
    LinearMap.trace R N ((P * Q) ^ m) = LinearMap.trace R N ((Q * P) ^ m) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [pow_succ_comm, mul_assoc, LinearMap.trace_mul_comm, pow_succ]
    simp only [mul_assoc]

theorem trace_pow_of_rank_one [Module.Free R N] [Module.Finite R N] (F : Module.End R N) (c : R)
    (ψ : N →ₗ[R] R) (w : N) (hF : ∀ y, F y = c • ψ y • w) (m : ℕ) (hm : 1 ≤ m) :
    LinearMap.trace R N (F ^ m) = (c * ψ w) ^ m := by
  have hF' : F = c • ψ.smulRight w := by
    ext y
    simp [hF]
  have key : ∀ k, F ^ (k + 1) = (c * ψ w) ^ k • F := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih]
      ext y
      simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, hF, smul_eq_mul, smul_smul]
      congr 1
      ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [key, map_smul, hF', map_smul, LinearMap.trace_smulRight, smul_eq_mul, smul_eq_mul]
  ring

end TracePowerCommute
end G
end PadicSections
