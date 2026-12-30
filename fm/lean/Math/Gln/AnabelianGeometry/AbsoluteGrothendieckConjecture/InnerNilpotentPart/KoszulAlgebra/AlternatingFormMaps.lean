import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open Module
noncomputable section

theorem exists_alternating_eq_wedge {K U W : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K W] {g : ℕ} (hg : 2 ≤ g) (hU : finrank K U = g) (hW : finrank K W = g)
    (o : U →ₗ[K] W →ₗ[K] K) (ho : Function.Injective o) (t : U →ₗ[K] U →ₗ[K] W →ₗ[K] K)
    (alt : ∀ φ κ, t φ φ κ = 0) (van : ∀ φ ψ κ, o φ κ = 0 → o ψ κ = 0 → t φ ψ κ = 0) :
    ∃ w : W, ∀ φ ψ κ, t φ ψ κ = o φ κ * o ψ w - o φ w * o ψ κ := by
  classical
  let e : Basis (Fin g) K W := finBasisOfFinrankEq K W hW
  let E : U ≃ₗ[K] Dual K W := LinearMap.linearEquivOfInjective o ho (by rw [Subspace.dual_finrank_eq, hU, hW])
  let u : Basis (Fin g) K U := e.dualBasis.map E.symm
  have hu : ∀ i j, o (u i) (e j) = if j = i then 1 else 0 := fun i j => by
    have : o (u i) = e.dualBasis i := E.apply_symm_apply _
    rw [this, Basis.dualBasis_apply_self]
  have anti : ∀ φ ψ κ, t φ ψ κ = -t ψ φ κ := fun φ ψ κ => by
    have := alt (φ + ψ) κ
    simp only [map_add, LinearMap.add_apply, alt] at this
    linear_combination this
  have z : ∀ i j k, i ≠ j → i ≠ k → t (u j) (u k) (e i) = 0 := fun i j k a b =>
    van _ _ _ (by rw [hu, if_neg a]) (by rw [hu, if_neg b])
  have same : ∀ i j k, i ≠ k → j ≠ k → t (u i) (u k) (e i) = t (u j) (u k) (e j) := fun i j k a b => by
    by_cases hij : i = j
    · rw [hij]
    · have := van (u i - u j) (u k) (e i + e j) (by simp [hu, hij, Ne.symm hij]) (by simp [hu, a, b])
      simp only [map_add, map_sub, LinearMap.sub_apply, z i j k hij a, z j i k (Ne.symm hij) b] at this
      linear_combination this
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  choose s hs using fun k : Fin g => exists_ne k
  let w : W := ∑ k, t (u (s k)) (u k) (e (s k)) • e k
  have hw : ∀ k, o (u k) w = t (u (s k)) (u k) (e (s k)) := fun k => by simp [w, hu]
  let R : U →ₗ[K] U →ₗ[K] W →ₗ[K] K := LinearMap.mk₂ K (fun φ ψ => o ψ w • o φ - o φ w • o ψ)
    (fun a b c => by simp only [map_add, LinearMap.add_apply]; module)
    (fun a b c => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; module)
    (fun a b c => by simp only [map_add, LinearMap.add_apply]; module)
    (fun a b c => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; module)
  have hR : t = R := u.ext fun j => u.ext fun k => e.ext fun i => by
    simp only [R, LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu, hw]
    by_cases a : i = j <;> by_cases b : i = k
    · subst a b; simp [alt]
    · subst a; simp [b, same i (s k) k b (hs k)]
    · subst b; rw [anti]; simp [a, same i (s j) j a (hs j)]
    · simp [a, b, z i j k a b]
  refine ⟨w, fun φ ψ κ => ?_⟩
  rw [hR]
  simp only [R, LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
