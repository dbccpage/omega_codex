import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.GeneratedModule

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

variable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) {n : ℕ}

theorem linearMap_pow_succ_apply_fin (f : (Fin n → X.A) →ₗ[X.Wk] (Fin n → X.A)) (N : ℕ) (v : Fin n → X.A) :
    (f ^ (N + 1)) v = (f ^ N) (f v) := by
  rw [Module.End.pow_apply, Function.iterate_succ_apply, ← Module.End.pow_apply]

section
variable (hX : X.IsFrobeniusLevelData) (hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c)
  (hi0 : x0 X.ist < X.q ^ n0 - 1) (E' : Submodule X.Wk (Fin n → X.A))
  (hE' : ∀ l : List ℕ, (∀ i ∈ l, i < X.q ^ n0) → ∀ m ∈ E',
      (fun c => X.ThetaOperator₂ n0 x0 (x0 X.ist) (l.foldr (fun i a => X.ThetaOperator₂ n0 x0 i a) (m c))) ∈ E')
include hX hW hi0 hE'

theorem theta_pow_apply_mem_fixedSubmodule (N : ℕ) (e : Fin n → X.A) (he : e ∈ E') :
    ((ThetaCoordwise X n0 x0 hW (x0 X.ist)) ^ N) e ∈ E' := by
  induction N generalizing e with
  | zero => simpa using he
  | succ N ih =>
    rw [linearMap_pow_succ_apply_fin]
    exact ih _ (hE' [] (fun _ h => absurd h List.not_mem_nil) e he)

theorem thetaCoordwise_pow_word_mem (j : ℕ) : ∀ (l : List ℕ) (m : Fin n → X.A), (∀ i ∈ l, i < X.q ^ n0) →
    m ∈ E' → ∀ N, j + 1 ≤ N →
    ((ThetaCoordwise X n0 x0 hW (x0 X.ist)) ^ N)
      (fun c => X.H X.ist ^ j * l.foldr (fun i a => X.ThetaOperator₂ n0 x0 i a) (m c)) ∈ E' := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro l m hl hm N hN
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hR := pow_q_pos X n0
  rw [linearMap_pow_succ_apply_fin]
  have hΦ : (ThetaCoordwise X n0 x0 hW (x0 X.ist))
      (fun c => X.H X.ist ^ j * l.foldr (fun i a => X.ThetaOperator₂ n0 x0 i a) (m c)) =
      fun c => X.H X.ist ^ ((x0 X.ist + j) / X.q ^ n0) *
        (((x0 X.ist + j) % X.q ^ n0) :: l).foldr (fun i a => X.ThetaOperator₂ n0 x0 i a) (m c) := by
    funext c
    exact theta_pow_mul_eq_pow_div_mul_theta_mod X n0 x0 hX _ _ _
  rw [hΦ]
  by_cases hj : j = 0
  · subst hj
    have h1 : (x0 X.ist + 0) / X.q ^ n0 = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (x0 X.ist + 0) % X.q ^ n0 = x0 X.ist := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    simp only [pow_zero, one_mul, List.foldr_cons]
    exact theta_pow_apply_mem_fixedSubmodule X n0 x0 hX hW hi0 E' hE' N' _ (hE' l hl m hm)
  · have hlt : (x0 X.ist + j) / X.q ^ n0 < j := by
      rw [Nat.div_lt_iff_lt_mul hR]
      have : 1 * (j - 1) ≤ X.q ^ n0 * (j - 1) := Nat.mul_le_mul_right _ hR
      have e : j * X.q ^ n0 = X.q ^ n0 * (j - 1) + X.q ^ n0 := by
        rw [mul_comm, ← Nat.mul_succ]; congr 1; omega
      omega
    refine ih _ hlt _ m ?_ hm N' (by omega)
    intro i' hi'
    rcases List.mem_cons.mp hi' with h | h
    · rw [h]; exact Nat.mod_lt _ hR
    · exact hl i' h

theorem eventually_thetaCoordwise_pow_mem_of_mem_thetaWordSpan (v : Fin n → X.A) (hv : v ∈ ThetaWordSpan X n0 x0 E') :
    ∃ N0, ∀ N, N0 ≤ N → ((ThetaCoordwise X n0 x0 hW (x0 X.ist)) ^ N) v ∈ E' := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, l, m, hl, hm, rfl⟩ := hx
    exact ⟨j + 1, fun N hN => thetaCoordwise_pow_word_mem X n0 x0 hX hW hi0 E' hE' j l m hl hm N hN⟩
  | zero => exact ⟨0, fun N _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    exact ⟨max N1 N2, fun N hN => by
      rw [map_add]; exact E'.add_mem (h1 N (by omega)) (h2 N (by omega))⟩
  | smul a x _ hx =>
    obtain ⟨N1, h1⟩ := hx
    exact ⟨N1, fun N hN => by rw [map_smul]; exact E'.smul_mem a (h1 N hN)⟩

theorem mem_of_mem_generated_of_thetaFixed (v : Fin n → X.A) (hv : v ∈ ThetaWordSpan X n0 x0 E')
    (hfix : ∀ c, v c ∈ X.LevelThetaFixedPoints n0 x0) : v ∈ E' := by
  obtain ⟨N0, h⟩ := eventually_thetaCoordwise_pow_mem_of_mem_thetaWordSpan X n0 x0 hX hW hi0 E' hE' v hv
  have hf : (ThetaCoordwise X n0 x0 hW (x0 X.ist)) v = v := by
    funext c; exact hfix c
  have := h N0 le_rfl
  rwa [Module.End.pow_apply, Function.iterate_fixed hf] at this

end

end FrobeniusLevelData
end Hzk
end G
end PadicSections
