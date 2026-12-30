import Gln.AnabelianGeometry.Foundations.Algebra.SemilinearDescent.FlatBaseChange

namespace PadicSections
namespace G
namespace Hzk

def InitialCoordSubmodule (C : Type) [CommRing C] (n k : ℕ) : Submodule C (Fin n → C) where
  carrier := {x | ∀ l : Fin n, k ≤ l.val → x l = 0}
  add_mem' {x y} hx hy l hl := by simp [hx l hl, hy l hl]
  zero_mem' l _ := rfl
  smul_mem' c x hx l hl := by simp [hx l hl]

theorem initialCoordSubmodule_mem {C : Type} [CommRing C] {n k : ℕ} {x : Fin n → C} :
    x ∈ InitialCoordSubmodule C n k ↔ ∀ l : Fin n, k ≤ l.val → x l = 0 := Iff.rfl

theorem initialCoordSubmodule_pivot {A C : Type} [CommRing A] [CommRing C] [Algebra A C] (t : A) (κ : ℕ)
    (htk : t ^ κ = 0) (hM : (Ideal.span {algebraMap A C t}).IsMaximal) (si0 : C →ₐ[A] C)
    {n : ℕ} (g : Fin n → Cˣ) (Bt : Submodule C (Fin n → C))
    (hBt : ∀ x ∈ Bt, (fun i => (g i : C) * si0 (x i)) ∈ Bt) (k : Fin n)
    (key : ∀ i : Fin n, ∀ ξ ∈ InitialCoordSubmodule C n k.val,
      (fun l => (g l : C) * si0 (ξ l)) - (g i : C) • ξ ∈ Bt →
      ∃ η : Fin n → A, (∀ l : Fin n, k.val ≤ l.val → η l = 0) ∧ (∀ l, η l ≠ 0 → g l = g i) ∧
        ξ - (fun l => algebraMap A C (η l)) ∈ Bt) :
    ∃ (m : ℕ) (v : Fin n → A), (∀ l : Fin n, k.val + 1 ≤ l.val → v l = 0) ∧ v k = t ^ m ∧
      (∀ l, v l ≠ 0 → g l = g k) ∧ (fun l => algebraMap A C (v l)) ∈ Bt ∧
      ∀ y ∈ Bt ⊓ InitialCoordSubmodule C n (k.val + 1), y k ∈ Ideal.span {algebraMap A C t ^ m} := by
  classical
  have hn : IsNilpotent (algebraMap A C t) := ⟨κ, by rw [← map_pow, htk, map_zero]⟩
  obtain ⟨m, hm1, hm2⟩ := exists_pow_mem_and_le_span_pow hM hn
    (Submodule.map (LinearMap.proj k : (Fin n → C) →ₗ[C] C) (Bt ⊓ InitialCoordSubmodule C n (k.val + 1)))
  obtain ⟨x, hx, hxk⟩ := Submodule.mem_map.mp hm1
  simp only [LinearMap.coe_proj, Function.eval] at hxk
  have hxB := (Submodule.mem_inf.mp hx).1
  have hxP := (Submodule.mem_inf.mp hx).2
  set ξ := Function.update x k 0 with hξ
  have hξP : ξ ∈ InitialCoordSubmodule C n k.val := by
    intro l hl
    rcases eq_or_ne l k with rfl | hlk
    · simp [hξ]
    · rw [hξ, Function.update_of_ne hlk]
      exact hxP l (by have : l.val ≠ k.val := fun h => hlk (Fin.ext h); omega)
  have hσ : si0 (algebraMap A C t ^ m) = algebraMap A C t ^ m := by
    rw [← map_pow, si0.commutes]
  have hE : (fun l => (g l : C) * si0 (ξ l)) - (g k : C) • ξ =
      (fun l => (g l : C) * si0 (x l)) - (g k : C) • x := by
    funext l
    rcases eq_or_ne l k with rfl | hlk
    · simp [hξ, hxk, hσ]
    · simp [hξ, Function.update_of_ne hlk]
  have hB1 : (fun l => (g l : C) * si0 (ξ l)) - (g k : C) • ξ ∈ Bt := by
    rw [hE]; exact Bt.sub_mem (hBt x hxB) (Bt.smul_mem _ hxB)
  obtain ⟨η, hηP, hηc, hηB⟩ := key k ξ hξP hB1
  refine ⟨m, Function.update η k (t ^ m), ?_, by simp, ?_, ?_, ?_⟩
  · intro l hl
    have hlk : l ≠ k := fun h => by rw [h] at hl; omega
    rw [Function.update_of_ne hlk]
    exact hηP l (by omega)
  · intro l hl
    rcases eq_or_ne l k with rfl | hlk
    · rfl
    · rw [Function.update_of_ne hlk] at hl
      exact hηc l hl
  · have he : (fun l => algebraMap A C (Function.update η k (t ^ m) l)) =
        x - (ξ - fun l => algebraMap A C (η l)) := by
      funext l
      rcases eq_or_ne l k with rfl | hlk
      · simp [hξ, hxk, hηP l le_rfl]
      · simp [hξ, Function.update_of_ne hlk]
    rw [he]
    exact Bt.sub_mem hxB hηB
  · intro y hy
    exact hm2 (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)

end Hzk
end G
end PadicSections
