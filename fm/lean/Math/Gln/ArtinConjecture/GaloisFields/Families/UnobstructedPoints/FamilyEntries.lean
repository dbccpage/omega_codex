import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainMapImages
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {R : Type} [CommRing R] (σ : bS D c →+* R)

def evS (n : ℕ) : bS D c →+* LevelWeightDiamondAlgebra D c n := Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n

theorem evalLevel_eq_apply (n : ℕ) (f : bS D c) : evS n f = f n := rfl

theorem levelProduct_eq_of_evalLevel_eq {f g : bS D c} (h : ∀ n, evS n f = evS n g) : f = g := funext h

theorem evalLevel_levelIndicator (n : ℕ) (X : Set ℕ) : evS n (levelIndicator (D := D) (c := c) X) = if n ∈ X then 1 else 0 := by
  show @ite _ _ _ _ _ = _
  split_ifs <;> rfl

theorem levelIndicator_mul_levelIndicator_of_subset {X Y : Set ℕ} (h : X ⊆ Y) : levelIndicator (D := D) (c := c) Y * levelIndicator X = levelIndicator X := by
  refine levelProduct_eq_of_evalLevel_eq fun n => ?_
  rw [map_mul, evalLevel_levelIndicator, evalLevel_levelIndicator]
  by_cases hn : n ∈ X
  · rw [if_pos (h hn), if_pos hn, one_mul]
  · rw [if_neg hn, mul_zero]

theorem sub_ind {X Y : Set ℕ} (h : X ⊆ Y) (hX : σ (levelIndicator X) = 1) : σ (levelIndicator Y) = 1 := by
  have := congrArg σ (levelIndicator_mul_levelIndicator_of_subset (D := D) (c := c) h)
  rwa [map_mul, hX, mul_one] at this

theorem sigma_congr {X : Set ℕ} (hX : σ (levelIndicator X) = 1) {f g : bS D c} (h : ∀ n ∈ X, evS n f = evS n g) :
    σ f = σ g := by
  have key : f * levelIndicator X = g * levelIndicator X := by
    refine levelProduct_eq_of_evalLevel_eq fun n => ?_
    rw [map_mul, map_mul, evalLevel_levelIndicator]
    by_cases hn : n ∈ X
    · rw [h n hn]
    · rw [if_neg hn, mul_zero, mul_zero]
  have := congrArg σ key
  rwa [map_mul, map_mul, hX, mul_one, mul_one] at this

theorem sigma_disj {X Y : Set ℕ} (hX : σ (levelIndicator X) = 1) (h : ∀ n, n ∈ Y → n ∉ X) : σ (levelIndicator Y) = 0 := by
  rw [← map_zero σ]
  refine sigma_congr σ hX fun n hn => ?_
  rw [evalLevel_levelIndicator, if_neg (fun hy => h n hy hn), map_zero]

def ent {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (i j : ℕ) : bS D c :=
  show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if h : i < rk' n ∧ j < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem specializedMatrix_apply_eq_entry {rk rk' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (i : Fin b) (j : Fin a) : matrixFamilyInAlgebra σ a b M i j = σ (ent M i.val j.val) := rfl

theorem evalLevel_entry {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (n i j : ℕ) :
    evS n (ent M i j) = if h : i < rk' n ∧ j < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := rfl

theorem specializedMatrix_mul_of_ranks (k1 k2 k3 : ℕ → ℕ) (a b e : ℕ) (hX : σ (levelIndicator {n | k1 n = a ∧ k2 n = b ∧ k3 n = e}) = 1)
    (M : ∀ n, Matrix (Fin (k3 n)) (Fin (k2 n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ b e M * matrixFamilyInAlgebra σ a b N = matrixFamilyInAlgebra σ a e (fun n => M n * N n) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [specializedMatrix_apply_eq_entry]
  simp only [← map_mul]
  rw [← map_sum]
  refine sigma_congr σ hX fun n hn => ?_
  obtain ⟨rfl, rfl, rfl⟩ := hn
  simp only [map_sum, map_mul, evalLevel_entry]
  rw [dif_pos ⟨i.isLt, j.isLt⟩, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [dif_pos ⟨i.isLt, l.isLt⟩, dif_pos ⟨l.isLt, j.isLt⟩]

theorem specializedMatrix_add_family (k1 k2 : ℕ → ℕ) (a b : ℕ) (M N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n + N n) = matrixFamilyInAlgebra σ a b M + matrixFamilyInAlgebra σ a b N := by
  ext i j
  rw [Matrix.add_apply]
  simp only [specializedMatrix_apply_eq_entry]
  rw [← map_add]
  congr 1
  refine levelProduct_eq_of_evalLevel_eq fun n => ?_
  rw [map_add]
  simp only [evalLevel_entry]
  split_ifs
  · rfl
  · rw [add_zero]

theorem specializedMatrix_smul (k1 k2 : ℕ → ℕ) (a b : ℕ) (M : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) (x : bS D c) :
    matrixFamilyInAlgebra σ a b (fun n => x n • M n) = σ x • matrixFamilyInAlgebra σ a b M := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [specializedMatrix_apply_eq_entry]
  rw [← map_mul]
  congr 1
  refine levelProduct_eq_of_evalLevel_eq fun n => ?_
  rw [map_mul]
  simp only [evalLevel_entry]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem specializedMatrix_one_of_rank_indicator (k : ℕ → ℕ) (a : ℕ) (hX : σ (levelIndicator {n | k n = a}) = 1) :
    matrixFamilyInAlgebra σ a a (fun n => (1 : Matrix (Fin (k n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n))) = 1 := by
  ext i j
  rw [specializedMatrix_apply_eq_entry, Matrix.one_apply]
  have he : (if i = j then (1 : R) else 0) = σ (if i = j then 1 else 0) := by split_ifs <;> simp
  rw [he]
  refine sigma_congr σ hX fun n hn => ?_
  obtain rfl := hn
  rw [evalLevel_entry, dif_pos ⟨i.isLt, j.isLt⟩, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (Fin.mk.inj h))), map_zero]

theorem levelwiseAlgebraMap_levelIndicator_eq (A : Set ℕ) : levelwiseAlgebraMap D c (levelIndicator A) = ind A := by
  funext n
  show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (evS n (levelIndicator A)) = @ite _ _ _ _ _
  rw [evalLevel_levelIndicator]
  split_ifs <;> simp

variable {L : Type} [Field L] (yt : bT D c →+* L) (yb : R →+* L) (hy : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ)
include hy

theorem rankAtPoint_eq_of_indicator_eq_one (k : ℕ → ℕ) (a : ℕ) (hX : σ (levelIndicator {n | k n = a}) = 1) : rankAtPoint yt k = a := by
  have hv : ∀ r, yt (ind {n | k n = r}) = yb (σ (levelIndicator {n | k n = r})) := fun r => by
    rw [← levelwiseAlgebraMap_levelIndicator_eq]; exact RingHom.congr_fun hy _
  have key : ∀ r, yt (ind {n | k n = r}) = 1 ↔ r = a := by
    intro r
    rw [hv]
    constructor
    · intro h
      by_contra hne
      rw [sigma_disj σ hX (fun n hn hn' => hne (hn.symm.trans hn')), map_zero] at h
      exact zero_ne_one h
    · rintro rfl
      rw [hX, map_one]
  unfold rankAtPoint
  rw [dif_pos ⟨a, (key _).2 rfl⟩]
  exact (Nat.find_eq_iff _).2 ⟨(key _).2 rfl, fun m hm h => (ne_of_lt hm) ((key m).1 h)⟩

theorem matrixAtPoint_apply₂ {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (i : Fin (rankAtPoint yt rk')) (j : Fin (rankAtPoint yt rk)) : matrixFamilyAtPoint yt M i j = yb (σ (ent M i.val j.val)) := by
  rw [← RingHom.comp_apply, ← hy, RingHom.comp_apply]
  show yt _ = yt _
  congr 1
  funext n
  show _ = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (evS n (ent M i.val j.val))
  rw [evalLevel_entry]
  split_ifs
  · rfl
  · rw [map_zero]


end ArtinGaloisProofs.ChainMapImages
