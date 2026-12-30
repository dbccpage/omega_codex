import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.ThirdDifference

namespace PadicSections.G.NormalForm₂

open PadicSections.G.ThirdDifferenceOperator

variable {r : ℕ} {A : Type} [AddCommGroup A]

def ee (i : Fin r) : Fin r → ℤ := fun j => if i = j then 1 else 0

def BB (f : (Fin r → ℤ) → A) (a b : Fin r → ℤ) : A := f (a + b) - f a - f b + f 0

def TruncateCoordinates (k : ℕ) (v : Fin r → ℤ) : Fin r → ℤ := fun i => if i.val < k then v i else 0

theorem sum_lt_succ (X : Fin r → A) (k : ℕ) (hk : k < r) :
    (∑ i : Fin r, if i.val < k + 1 then X i else 0) =
      (∑ i : Fin r, if i.val < k then X i else 0) + X ⟨k, hk⟩ := by
  have : ∀ i : Fin r, (if i.val < k + 1 then X i else 0) =
      (if i.val < k then X i else 0) + (if (⟨k, hk⟩ : Fin r) = i then X i else 0) := by
    intro i
    by_cases h1 : i.val < k
    · have h2 : (⟨k, hk⟩ : Fin r) ≠ i := fun h => by subst h; simp at h1
      simp [h1, h2, show i.val < k + 1 by omega]
    · by_cases h2 : (⟨k, hk⟩ : Fin r) = i
      · subst h2; simp
      · have h3 : ¬ i.val < k + 1 := fun h => h2 (Fin.ext (by simp; omega))
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem secondDifference_comm₂ {f : (Fin r → ℤ) → A} (a b : Fin r → ℤ) : BB f a b = BB f b a := by
  unfold BB; rw [add_comm a b]; abel

section

variable {f : (Fin r → ℤ) → A} (hf : T3 f)
include hf

theorem second_difference_eq_BB (x a b : Fin r → ℤ) :
    f (x + a + b) - f (x + a) - f (x + b) + f x = BB f a b := by
  have h := hf 0 a b x
  simp only [d3, zero_add] at h
  unfold BB
  rw [← sub_eq_zero, ← h, show x + a + b = a + b + x by abel, show x + a = a + x by abel,
    show x + b = b + x by abel]
  abel

theorem BB_map_add_left (a a' b : Fin r → ℤ) : BB f (a + a') b = BB f a b + BB f a' b := by
  have h := second_difference_eq_BB hf a a' b
  unfold BB at h ⊢
  rw [← h]; abel

def SecondDifferenceHom (b : Fin r → ℤ) : (Fin r → ℤ) →+ A :=
  AddMonoidHom.mk' (fun a => BB f a b) (fun a a' => BB_map_add_left hf a a' b)

theorem BB_map_zsmul_left (m : ℤ) (a b : Fin r → ℤ) : BB f (m • a) b = m • BB f a b :=
  map_zsmul (SecondDifferenceHom hf b) m a

theorem BB_eq_sum_coord_smul (x b : Fin r → ℤ) : BB f x b = ∑ j, x j • BB f (ee j) b := by
  have hx : x = ∑ j, x j • ee j := pi_eq_sum_univ x
  have h : SecondDifferenceHom hf b (∑ j, x j • ee j) = ∑ j, x j • BB f (ee j) b := by
    rw [map_sum]; simp only [map_zsmul]; rfl
  rw [← hx] at h; exact h

theorem f_zsmul (e : Fin r → ℤ) (n : ℤ) :
    f (n • e) = f 0 + n • (f e - f 0) + cc n • BB f e e := by
  have step : ∀ m : ℤ, f ((m + 1) • e) - (f 0 + (m + 1) • (f e - f 0) + cc (m + 1) • BB f e e) =
      f (m • e) - (f 0 + m • (f e - f 0) + cc m • BB f e e) := by
    intro m
    have h1 : f ((m + 1) • e) = f (m • e) + f e - f 0 + BB f (m • e) e := by
      rw [add_smul, one_smul]; unfold BB; abel
    rw [h1, BB_map_zsmul_left hf, cc_succ, add_smul, add_smul, one_smul]; abel
  have key : ∀ m : ℤ, f (m • e) - (f 0 + m • (f e - f 0) + cc m • BB f e e) = 0 := by
    intro m
    refine Int.induction_on m ?_ ?_ ?_
    · simp [cc_zero]
    · intro i ih; rw [step, ih]
    · intro i ih
      have h := step (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      exact h.symm
  exact sub_eq_zero.mp (key n)

theorem f_partial (v : Fin r → ℤ) (k : ℕ) :
    f (TruncateCoordinates k v) = f 0 + ∑ i : Fin r, if i.val < k then
      (v i • (f (ee i) - f 0) + cc (v i) • BB f (ee i) (ee i) +
        ∑ j ∈ Finset.univ.filter (fun j => j < i), (v i * v j) • BB f (ee j) (ee i)) else 0 := by
  induction k with
  | zero =>
    have : TruncateCoordinates 0 v = 0 := by funext i; simp [TruncateCoordinates]
    simp [this]
  | succ k ih =>
    by_cases hk : k < r
    · have hP : TruncateCoordinates (k + 1) v = TruncateCoordinates k v + v ⟨k, hk⟩ • ee ⟨k, hk⟩ := by
        funext i
        simp only [TruncateCoordinates, ee, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h1 : i.val < k
        · have h2 : (⟨k, hk⟩ : Fin r) ≠ i := fun h => by subst h; simp at h1
          simp [h1, h2, show i.val < k + 1 by omega]
        · by_cases h2 : (⟨k, hk⟩ : Fin r) = i
          · subst h2; simp
          · have h3 : ¬ i.val < k + 1 := fun h => h2 (Fin.ext (by simp; omega))
            simp [h1, h2, h3]
      have h1 : f (TruncateCoordinates k v + v ⟨k, hk⟩ • ee ⟨k, hk⟩) = f (TruncateCoordinates k v) + f (v ⟨k, hk⟩ • ee ⟨k, hk⟩) - f 0 +
          BB f (TruncateCoordinates k v) (v ⟨k, hk⟩ • ee ⟨k, hk⟩) := by
        unfold BB; abel
      have h2 : BB f (TruncateCoordinates k v) (v ⟨k, hk⟩ • ee ⟨k, hk⟩) =
          ∑ j ∈ Finset.univ.filter (fun j => j < (⟨k, hk⟩ : Fin r)),
            (v ⟨k, hk⟩ * v j) • BB f (ee j) (ee ⟨k, hk⟩) := by
        rw [secondDifference_comm₂, BB_map_zsmul_left hf, secondDifference_comm₂, BB_eq_sum_coord_smul hf, Finset.smul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        by_cases hj : j < (⟨k, hk⟩ : Fin r)
        · have : j.val < k := hj
          simp [TruncateCoordinates, this, hj]
        · have : ¬ j.val < k := hj
          simp [TruncateCoordinates, this, hj]
      rw [hP, h1, h2, f_zsmul hf, ih, sum_lt_succ (fun i => v i • (f (ee i) - f 0) +
        cc (v i) • BB f (ee i) (ee i) +
        ∑ j ∈ Finset.univ.filter (fun j => j < i), (v i * v j) • BB f (ee j) (ee i)) k hk]
      abel
    · have hc : ∀ i : Fin r, (i.val < k + 1 ↔ i.val < k) := fun i => by have := i.isLt; omega
      have hP : TruncateCoordinates (k + 1) v = TruncateCoordinates k v := by
        funext i; simp only [TruncateCoordinates, hc]
      rw [hP, ih]; simp only [hc]

theorem rep (v : Fin r → ℤ) :
    f v = QuadraticNormalForm (f 0) (fun i => f (ee i) - f 0) (fun i => BB f (ee i) (ee i))
      (fun j i => BB f (ee j) (ee i)) v := by
  have hv : TruncateCoordinates r v = v := by funext i; simp [TruncateCoordinates]
  have h := f_partial hf v r
  rw [hv] at h
  rw [h]; unfold QuadraticNormalForm
  simp only [Fin.is_lt, if_true]
  rw [Finset.sum_add_distrib]; abel

end

end PadicSections.G.NormalForm₂
