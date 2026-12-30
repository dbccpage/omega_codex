import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] (y : bT D c →+* L)

theorem evN_ind (A : Set ℕ) (n : ℕ) : evN n (ind (D := D) (c := c) A) = if n ∈ A then 1 else 0 := rfl

theorem y_congr {A : Set ℕ} (hA : y (ind A) = 1) {t t' : bT D c} (h : ∀ n ∈ A, t.at n = t'.at n) : y t = y t' := by
  have e : ind A * t = ind A * t' := funext fun n => by
    change (if n ∈ A then (1 : AbstractLevelHeckeAlgebra D c n) else 0) * t.at n = (if n ∈ A then (1 : AbstractLevelHeckeAlgebra D c n) else 0) * t'.at n
    by_cases hn : n ∈ A
    · rw [h n hn]
    · simp [hn]
  simpa [hA] using congrArg y e

def Bdd (rk : ℕ → ℕ) : Prop := ∃ R, ∀ n, rk n ≤ R

theorem rk_spec {rk : ℕ → ℕ} (h : Bdd rk) : y (ind {n | rk n = rankAtPoint y rk}) = 1 := by
  obtain ⟨R, hR⟩ := h
  have hsum : (∑ r ∈ Finset.range (R + 1), ind (D := D) (c := c) {n | rk n = r}) = 1 := funext fun n => by
    change evN n (∑ r ∈ Finset.range (R + 1), ind (D := D) (c := c) {n | rk n = r}) = 1
    rw [map_sum, Finset.sum_eq_single (rk n)]
    · rw [evN_ind, if_pos]; exact (rfl : rk n = rk n)
    · intro r _ hr; rw [evN_ind, if_neg]; exact Ne.symm hr
    · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hR n))) hn
  have h1 := congrArg y hsum
  rw [map_sum, map_one] at h1
  obtain ⟨r, -, hr⟩ : ∃ r ∈ Finset.range (R + 1), y (ind {n | rk n = r}) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
  have hid : y (ind {n | rk n = r}) * y (ind {n | rk n = r}) = y (ind {n | rk n = r}) := by
    rw [← map_mul]; congr 1; funext n
    change evN n (ind (D := D) (c := c) {n | rk n = r}) * evN n (ind (D := D) (c := c) {n | rk n = r}) =
      evN n (ind (D := D) (c := c) {n | rk n = r})
    rw [evN_ind]
    split_ifs <;> simp
  have hex : ∃ r, y (ind {n | rk n = r}) = 1 := ⟨r, mul_right_cancel₀ hr (hid.trans (one_mul _).symm)⟩
  unfold rankAtPoint
  rw [dif_pos hex]
  exact Nat.find_spec hex

def ent {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a b : ℕ) : bT D c :=
  show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
    if h : a < rk' n ∧ b < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0

theorem matY_apply_eq_ent {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a b) :
    matrixFamilyAtPoint y M a b = y (ent M a.1 b.1) := rfl

theorem matY_mul {rk rk' rk'' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk'' n)) (Fin (rk' n)) (LevelWeightDiamondAlgebra D c n))
    (N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (h : Bdd rk') :
    matrixFamilyAtPoint y M * matrixFamilyAtPoint y N = matrixFamilyAtPoint y fun n => M n * N n := by
  ext a b
  rw [Matrix.mul_apply, matY_apply_eq_ent]
  simp only [matY_apply_eq_ent, ← map_mul, ← map_sum]
  refine y_congr y (rk_spec y h) fun n hn => ?_
  have hn : rk' n = rankAtPoint y rk' := hn
  change evN n (∑ x : Fin (rankAtPoint y rk'), ent M a.1 x.1 * ent N x.1 b.1) = (ent (fun n => M n * N n) a.1 b.1).at n
  rw [map_sum, ← Equiv.sum_comp (finCongr hn)]
  by_cases hab : a.val < rk'' n ∧ b.val < rk n
  · rw [show (ent (fun n => M n * N n) a.1 b.1).at n = _ from dif_pos hab]
    simp only [Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg₂ (· * ·) (dif_pos (show a.val < rk'' n ∧ x.val < rk' n from ⟨hab.1, x.2⟩))
      (dif_pos (show x.val < rk' n ∧ b.val < rk n from ⟨x.2, hab.2⟩))
  · rw [show (ent (fun n => M n * N n) a.1 b.1).at n = _ from dif_neg hab]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_mul]
    by_cases ha : a.val < rk'' n
    · exact mul_eq_zero_of_right _ (dif_neg fun h => hab ⟨ha, h.2⟩)
    · exact mul_eq_zero_of_left (dif_neg fun h => ha h.1) _

theorem matY_sub {rk rk' : ℕ → ℕ} (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint y (fun n => M n - N n) = matrixFamilyAtPoint y M - matrixFamilyAtPoint y N := by
  ext a b
  rw [Matrix.sub_apply, matY_apply_eq_ent, matY_apply_eq_ent, matY_apply_eq_ent, ← map_sub]
  congr 1; funext n
  change ent (fun n => M n - N n) a.1 b.1 n = ent M a.1 b.1 n - ent N a.1 b.1 n
  unfold ent
  dsimp only
  split_ifs with h
  · rw [Matrix.sub_apply, map_sub]
  · rw [sub_zero]

theorem matY_zero {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (h : ∀ n, M n = 0) :
    matrixFamilyAtPoint y M = 0 := by
  ext a b
  have e : ent M a.1 b.1 = 0 := funext fun n => by
    unfold ent; split_ifs with hh
    · rw [h n]; simp; rfl
    · rfl
  rw [matY_apply_eq_ent, e, map_zero]; rfl

variable {rk : ℕ → ℕ → ℕ} {d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)}
  (hR : ∀ i, Bdd fun n => rk n i)
include hR

theorem coboundaries_le_cocycles_at_point (dd : ∀ n i, d n (i + 1) * d n i = 0) (i : ℕ) : BoundariesAtPoint₂ y rk d i ≤ CyclesAtPoint₂ y rk d i := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    rintro _ ⟨z, rfl⟩
    rw [CyclesAtPoint₂, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, matY_mul y _ _ (hR _),
      matY_zero y _ fun n => dd n i, zero_mulVec]

theorem matY_mulVec_mem_Zy (u : ∀ n i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)) (hu : ∀ n, IsChain (d n) (u n)) (i : ℕ)
    {x} (hx : x ∈ CyclesAtPoint₂ y rk d i) : (matrixFamilyAtPoint y fun n => u n i) *ᵥ x ∈ CyclesAtPoint₂ y rk d i := by
  rw [CyclesAtPoint₂, LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  rw [mulVec_mulVec, matY_mul y _ _ (hR _)]
  simp only [hu _ i]
  rw [← matY_mul y (fun n => u n (i + 1)) (fun n => d n i) (hR _), ← mulVec_mulVec, hx, mulVec_zero]

theorem By_stab (u : ∀ n i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)) (hu : ∀ n, IsChain (d n) (u n)) (i : ℕ)
    {x} (hx : x ∈ BoundariesAtPoint₂ y rk d i) : (matrixFamilyAtPoint y fun n => u n i) *ᵥ x ∈ BoundariesAtPoint₂ y rk d i := by
  cases i with
  | zero => simp only [BoundariesAtPoint₂, Submodule.mem_bot] at hx ⊢; rw [hx, mulVec_zero]
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    refine ⟨(matrixFamilyAtPoint y fun n => u n i) *ᵥ z, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec]
    rw [matY_mul y _ _ (hR _), matY_mul y _ _ (hR _)]
    simp only [hu _ i]

end ArtinGaloisProofs.f7_72
