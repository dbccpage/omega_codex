import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.RankCount
import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

section mats
variable {B : Base} {D : Datum B} {c : Coef B} {A : Type} [CommRing A] (σ : bS D c →+* A)

def evS (n : ℕ) : bS D c →+* LevelWeightDiamondAlgebra D c n := Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n

theorem evalLevel_apply (n : ℕ) (X : bS D c) : evS n X = X n := rfl

theorem levelProduct_ext {X Y : bS D c} (h : ∀ n, evS n X = evS n Y) : X = Y := funext h

theorem sig_eq_of_ind (P : Set ℕ) (hP : σ (levelIndicator P) = 1) (X Y : bS D c) (h : ∀ n ∈ P, evS n X = evS n Y) :
    σ X = σ Y := by
  have e : X * levelIndicator P = Y * levelIndicator P := levelProduct_ext fun n => by
    rw [map_mul, map_mul]
    by_cases hn : n ∈ P
    · rw [h n hn]
    · have : evS n (levelIndicator (D := D) (c := c) P) = 0 := by
        rw [evalLevel_apply]; simp [levelIndicator, hn]
      rw [this, mul_zero, mul_zero]
  calc σ X = σ X * σ (levelIndicator P) := by rw [hP, mul_one]
    _ = σ (X * levelIndicator P) := (map_mul σ _ _).symm
    _ = σ (Y * levelIndicator P) := by rw [e]
    _ = σ Y := by rw [map_mul, hP, mul_one]

theorem sig_ind_sup (P Y : Set ℕ) (hP : σ (levelIndicator P) = 1) (hPY : P ⊆ Y) : σ (levelIndicator (D := D) (c := c) Y) = 1 := by
  rw [sig_eq_of_ind σ P hP (levelIndicator Y) 1 fun n hn => by rw [map_one, evalLevel_apply]; simp [levelIndicator, hPY hn], map_one]

def paddedEntryFamily {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (i j : ℕ) : bS D c :=
  show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if h : i < rk' n ∧ j < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem specializedMatrix_apply_eq_paddedEntryFamily {rk rk' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (i : Fin b) (j : Fin a) : matrixFamilyInAlgebra σ a b M i j = σ (paddedEntryFamily M i j) := rfl

theorem evalLevel_paddedEntryFamily {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (i j n : ℕ) :
    evS n (paddedEntryFamily M i j) = if h : i < rk' n ∧ j < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := rfl

theorem aux_sum {S : Type} [CommRing S] {p q s a b e : ℕ} (hp : p = a) (hq : q = b) (hs : s = e)
    (M : Matrix (Fin s) (Fin q) S) (N : Matrix (Fin q) (Fin p) S) (i : Fin e) (j : Fin a) :
    ∑ l : Fin b, (if h : i.val < s ∧ l.val < q then M ⟨i, h.1⟩ ⟨l, h.2⟩ else 0) *
      (if h : l.val < q ∧ j.val < p then N ⟨l, h.1⟩ ⟨j, h.2⟩ else 0) =
    if h : i.val < s ∧ j.val < p then (M * N) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
  subst hp hq hs
  simp [Matrix.mul_apply]

theorem specializedMatrix_mul (P : Set ℕ) (hP : σ (levelIndicator P) = 1) {k1 k2 k3 : ℕ → ℕ} {a b e : ℕ}
    (h1 : ∀ n ∈ P, k1 n = a) (h2 : ∀ n ∈ P, k2 n = b) (h3 : ∀ n ∈ P, k3 n = e)
    (M : ∀ n, Matrix (Fin (k3 n)) (Fin (k2 n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ b e M * matrixFamilyInAlgebra σ a b N = matrixFamilyInAlgebra σ a e (fun n => M n * N n) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [specializedMatrix_apply_eq_paddedEntryFamily, ← map_mul, ← map_sum]
  apply sig_eq_of_ind σ P hP
  intro n hn
  rw [map_sum]
  simp only [map_mul, evalLevel_paddedEntryFamily]
  exact aux_sum (h1 n hn) (h2 n hn) (h3 n hn) (M n) (N n) i j

theorem specializedMatrix_sub {rk rk' : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n - N n) = matrixFamilyInAlgebra σ a b M - matrixFamilyInAlgebra σ a b N := by
  ext i j
  rw [Matrix.sub_apply, specializedMatrix_apply_eq_paddedEntryFamily, specializedMatrix_apply_eq_paddedEntryFamily, specializedMatrix_apply_eq_paddedEntryFamily, ← map_sub]
  congr 1
  refine levelProduct_ext fun n => ?_
  rw [map_sub]
  simp only [evalLevel_paddedEntryFamily]
  split_ifs <;> simp

theorem specializedMatrix_add {rk rk' : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n + N n) = matrixFamilyInAlgebra σ a b M + matrixFamilyInAlgebra σ a b N := by
  ext i j
  rw [Matrix.add_apply, specializedMatrix_apply_eq_paddedEntryFamily, specializedMatrix_apply_eq_paddedEntryFamily, specializedMatrix_apply_eq_paddedEntryFamily, ← map_add]
  congr 1
  refine levelProduct_ext fun n => ?_
  rw [map_add]
  simp only [evalLevel_paddedEntryFamily]
  split_ifs <;> simp

theorem specializedMatrix_one_of_indicator (P : Set ℕ) (hP : σ (levelIndicator P) = 1) {k : ℕ → ℕ} {a : ℕ} (hk : ∀ n ∈ P, k n = a) :
    matrixFamilyInAlgebra σ a a (fun n => (1 : Matrix (Fin (k n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n))) = 1 := by
  ext i j
  rw [specializedMatrix_apply_eq_paddedEntryFamily, Matrix.one_apply, ← map_one σ, ← map_zero σ, ← apply_ite σ]
  apply sig_eq_of_ind σ P hP
  intro n hn
  rw [evalLevel_paddedEntryFamily]
  have hkn := hk n hn
  subst hkn
  by_cases hij : i = j
  · subst hij; simp
  · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp [hij, Matrix.one_apply, this]

end mats
end ArtinGaloisProofs.GeneralisedEigenspaceDimension
