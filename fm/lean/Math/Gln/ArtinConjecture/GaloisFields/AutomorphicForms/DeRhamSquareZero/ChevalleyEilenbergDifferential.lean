import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeRhamDifferentialSquare

variable {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]

def pr (b : L → L → L) : (k : ℕ) → (L [⋀^Fin k]→ₗ[ℂ] W) → (Fin (k + 1) → L) → W
  | 0, _, _ => 0
  | k' + 1, ω, X => ∑ i : Fin (k' + 2), ∑ m : Fin (k' + 2), if i < m then
      ((-1 : ℂ) ^ ((i : ℕ) + (m : ℕ))) • ω (Fin.cons (b (X i) (X m))
        (Fin.removeNth ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩ (Fin.removeNth i X))) else 0

def ce (b : L → L → L) (a : L → W →ₗ[ℂ] W) (k : ℕ) (ω : L [⋀^Fin k]→ₗ[ℂ] W) (X : Fin (k + 1) → L) : W :=
  (∑ i : Fin (k + 1), ((-1 : ℂ) ^ (i : ℕ)) • a (X i) (ω (Fin.removeNth i X))) + pr b k ω X

variable (b : L →ₗ[ℂ] L →ₗ[ℂ] L) (a : L →ₗ[ℂ] W →ₗ[ℂ] W)

def actF {k : ℕ} (ω : L [⋀^Fin k]→ₗ[ℂ] W) : L →ₗ[ℂ] L [⋀^Fin k]→ₗ[ℂ] W where
  toFun x := (a x).compAlternatingMap ω
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def brF {k : ℕ} (ω : L [⋀^Fin (k + 1)]→ₗ[ℂ] W) : L →ₗ[ℂ] L →ₗ[ℂ] L [⋀^Fin k]→ₗ[ℂ] W where
  toFun x := ω.curryLeft ∘ₗ b x
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def dd : (k : ℕ) → (L [⋀^Fin k]→ₗ[ℂ] W) → L [⋀^Fin (k + 1)]→ₗ[ℂ] W
  | 0, ω => AlternatingMap.alternatizeUncurryFin (actF a ω)
  | k + 1, ω => AlternatingMap.alternatizeUncurryFin (actF a ω) +
      (-(1 / 2 : ℂ)) • AlternatingMap.alternatizeUncurryFin
        (AlternatingMap.alternatizeUncurryFinLM ∘ₗ brF b ω)

theorem zsm (n : ℕ) (w : W) : ((-1 : ℤ) ^ n) • w = ((-1 : ℂ) ^ n) • w := by
  rw [← Int.cast_smul_eq_zsmul ℂ]; simp

theorem tri {k : ℕ} (G : Fin (k + 2) → Fin (k + 2) → W) :
    (∑ i : Fin (k + 2), ∑ m : Fin (k + 2), if i < m then G i m else 0) =
      ∑ i : Fin (k + 1), ∑ j ≥ i, G i.castSucc j.succ := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ m : Fin (k + 2), ¬ (Fin.last (k + 1) < m) := fun m => not_lt.2 (Fin.le_last m)
  simp only [h1, if_false, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_lt_succ_iff, Fin.not_lt_zero, if_false, zero_add]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j; simp

theorem act_part (k : ℕ) (ω : L [⋀^Fin k]→ₗ[ℂ] W) (X : Fin (k + 1) → L) :
    AlternatingMap.alternatizeUncurryFin (actF a ω) X =
      ∑ i : Fin (k + 1), ((-1 : ℂ) ^ (i : ℕ)) • a (X i) (ω (Fin.removeNth i X)) := by
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  simp [actF, zsm]

theorem fix_idx {k : ℕ} (j : Fin (k + 1)) (h : (j.succ : ℕ) - 1 < k + 1) :
    (⟨(j.succ : ℕ) - 1, h⟩ : Fin (k + 1)) = j := Fin.ext (by simp)

theorem pair_part (hb : ∀ X Y, b X Y = -b Y X) (k : ℕ) (ω : L [⋀^Fin (k + 1)]→ₗ[ℂ] W)
    (X : Fin (k + 2) → L) :
    (-(1 / 2 : ℂ)) • AlternatingMap.alternatizeUncurryFin
        (AlternatingMap.alternatizeUncurryFinLM ∘ₗ brF b ω) X = pr (fun X Y => b X Y) (k + 1) ω X := by
  rw [AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply]
  simp only [pr]
  rw [tri, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 : ∀ x y (Z : Fin k → L), brF b ω x y Z = ω (Fin.cons (b x y) Z) := fun _ _ _ => rfl
  rw [e2, e2, hb (X j.succ), fix_idx, zsm]
  have e3 : ∀ (v : L) (Z : Fin k → L), ω (Fin.cons (-v) Z) = -ω (Fin.cons v Z) := fun v Z => by
    show ω.curryLeft (-v) Z = -(ω.curryLeft v Z); rw [map_neg]; rfl
  rw [e3, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
  congr 1
  simp only [Fin.val_castSucc, Fin.val_succ, pow_add, pow_one]
  ring

theorem dd_apply_eq_chevalleyEilenberg (hb : ∀ X Y, b X Y = -b Y X) (k : ℕ) (ω : L [⋀^Fin k]→ₗ[ℂ] W) (X : Fin (k + 1) → L) :
    dd b a k ω X = ce (fun X Y => b X Y) (fun X => a X) k ω X := by
  cases k with
  | zero => simp [dd, ce, act_part, pr]
  | succ k => rw [dd, AlternatingMap.add_apply, AlternatingMap.smul_apply, act_part, pair_part b hb]; rfl

end ArtinGaloisProofs.DeRhamDifferentialSquare
