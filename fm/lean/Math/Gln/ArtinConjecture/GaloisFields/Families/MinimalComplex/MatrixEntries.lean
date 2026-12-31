import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankEvaluationAtPoint
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {R : Type} [CommRing R] (σ : bS D c →+* R)

def evS (n : ℕ) : bS D c →+* LevelWeightDiamondAlgebra D c n := Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n

theorem evS_apply (n : ℕ) (f : bS D c) : evS n f = f n := rfl

theorem ext_evS {f g : bS D c} (h : ∀ n, evS n f = evS n g) : f = g := funext h

theorem evS_indS (n : ℕ) (X : Set ℕ) : evS n (levelIndicator (D := D) (c := c) X) = if n ∈ X then 1 else 0 := by
  show @ite _ _ _ _ _ = _
  split_ifs <;> rfl

theorem indS_mul_indS_of_subset {X Y : Set ℕ} (h : X ⊆ Y) : levelIndicator (D := D) (c := c) Y * levelIndicator X = levelIndicator X := by
  refine ext_evS fun n => ?_
  rw [map_mul, evS_indS, evS_indS]
  by_cases hn : n ∈ X
  · rw [if_pos (h hn), if_pos hn, one_mul]
  · rw [if_neg hn, mul_zero]

theorem sub_ind {X Y : Set ℕ} (h : X ⊆ Y) (hX : σ (levelIndicator X) = 1) : σ (levelIndicator Y) = 1 := by
  have := congrArg σ (indS_mul_indS_of_subset (D := D) (c := c) h)
  rwa [map_mul, hX, mul_one] at this

theorem sigma_congr {X : Set ℕ} (hX : σ (levelIndicator X) = 1) {f g : bS D c} (h : ∀ n ∈ X, evS n f = evS n g) :
    σ f = σ g := by
  have key : f * levelIndicator X = g * levelIndicator X := by
    refine ext_evS fun n => ?_
    rw [map_mul, map_mul, evS_indS]
    by_cases hn : n ∈ X
    · rw [h n hn]
    · rw [if_neg hn, mul_zero, mul_zero]
  have := congrArg σ key
  rwa [map_mul, map_mul, hX, mul_one, mul_one] at this

theorem sigma_disj {X Y : Set ℕ} (hX : σ (levelIndicator X) = 1) (h : ∀ n, n ∈ Y → n ∉ X) : σ (levelIndicator Y) = 0 := by
  rw [← map_zero σ]
  refine sigma_congr σ hX fun n hn => ?_
  rw [evS_indS, if_neg (fun hy => h n hy hn), map_zero]

def ent {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (i j : ℕ) : bS D c :=
  show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if h : i < rk' n ∧ j < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem matS_apply₂ {rk rk' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (i : Fin b) (j : Fin a) : matrixFamilyInAlgebra σ a b M i j = σ (ent M i.val j.val) := rfl

theorem evS_ent {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (n i j : ℕ) :
    evS n (ent M i j) = if h : i < rk' n ∧ j < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := rfl

theorem matS_mul (k1 k2 k3 : ℕ → ℕ) (a b e : ℕ) (hX : σ (levelIndicator {n | k1 n = a ∧ k2 n = b ∧ k3 n = e}) = 1)
    (M : ∀ n, Matrix (Fin (k3 n)) (Fin (k2 n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ b e M * matrixFamilyInAlgebra σ a b N = matrixFamilyInAlgebra σ a e (fun n => M n * N n) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [matS_apply₂]
  simp only [← map_mul]
  rw [← map_sum]
  refine sigma_congr σ hX fun n hn => ?_
  obtain ⟨rfl, rfl, rfl⟩ := hn
  simp only [map_sum, map_mul, evS_ent]
  rw [dif_pos ⟨i.isLt, j.isLt⟩, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [dif_pos ⟨i.isLt, l.isLt⟩, dif_pos ⟨l.isLt, j.isLt⟩]

theorem matS_add (k1 k2 : ℕ → ℕ) (a b : ℕ) (M N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n + N n) = matrixFamilyInAlgebra σ a b M + matrixFamilyInAlgebra σ a b N := by
  ext i j
  rw [Matrix.add_apply]
  simp only [matS_apply₂]
  rw [← map_add]
  congr 1
  refine ext_evS fun n => ?_
  rw [map_add]
  simp only [evS_ent]
  split_ifs
  · rfl
  · rw [add_zero]

theorem matS_smul (k1 k2 : ℕ → ℕ) (a b : ℕ) (M : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) (x : bS D c) :
    matrixFamilyInAlgebra σ a b (fun n => x n • M n) = σ x • matrixFamilyInAlgebra σ a b M := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [matS_apply₂]
  rw [← map_mul]
  congr 1
  refine ext_evS fun n => ?_
  rw [map_mul]
  simp only [evS_ent]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem matS_one (k : ℕ → ℕ) (a : ℕ) (hX : σ (levelIndicator {n | k n = a}) = 1) :
    matrixFamilyInAlgebra σ a a (fun n => (1 : Matrix (Fin (k n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n))) = 1 := by
  ext i j
  rw [matS_apply₂, Matrix.one_apply]
  have he : (if i = j then (1 : R) else 0) = σ (if i = j then 1 else 0) := by split_ifs <;> simp
  rw [he]
  refine sigma_congr σ hX fun n hn => ?_
  obtain rfl := hn
  rw [evS_ent, dif_pos ⟨i.isLt, j.isLt⟩, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (Fin.mk.inj h))), map_zero]

theorem levelwiseAlgebraMap_indS (A : Set ℕ) : levelwiseAlgebraMap D c (levelIndicator A) = ind A := by
  funext n
  show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (evS n (levelIndicator A)) = @ite _ _ _ _ _
  rw [evS_indS]
  split_ifs <;> simp

variable {L : Type} [Field L] (yt : bT D c →+* L) (yb : R →+* L) (hy : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ)
include hy

theorem rankAtPoint_eq_of_indS_eq_one (k : ℕ → ℕ) (a : ℕ) (hX : σ (levelIndicator {n | k n = a}) = 1) : rankAtPoint yt k = a := by
  have hv : ∀ r, yt (ind {n | k n = r}) = yb (σ (levelIndicator {n | k n = r})) := fun r => by
    rw [← levelwiseAlgebraMap_indS]; exact RingHom.congr_fun hy _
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

theorem matY_apply {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (i : Fin (rankAtPoint yt rk')) (j : Fin (rankAtPoint yt rk)) : matrixFamilyAtPoint yt M i j = yb (σ (ent M i.val j.val)) := by
  rw [← RingHom.comp_apply, ← hy, RingHom.comp_apply]
  show yt _ = yt _
  congr 1
  funext n
  show _ = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (evS n (ent M i.val j.val))
  rw [evS_ent]
  split_ifs
  · rfl
  · rw [map_zero]

end ArtinGaloisProofs.RankEvaluationAtPoint

open ArtinGaloisProofs.RankEvaluationAtPoint in
theorem ArtinGalois.Fam.patternMatrixRingHom_holds : ArtinGalois.Fam.PatternMatrixRingHom := by
  unfold ArtinGalois.Fam.PatternMatrixRingHom
  intro B D c R _ σ
  refine ⟨fun X Y h hX => sub_ind σ h hX, fun k1 k2 k3 a b e hX M N => matS_mul σ k1 k2 k3 a b e hX M N,
    fun k1 k2 a b M N => ⟨matS_add σ k1 k2 a b M N, fun x => matS_smul σ k1 k2 a b M x⟩,
    fun k a hX => matS_one σ k a hX, ?_⟩
  intro L _ yt yb hy k k' a b hk hk'
  refine ⟨rankAtPoint_eq_of_indS_eq_one σ yt yb hy k a hk, rankAtPoint_eq_of_indS_eq_one σ yt yb hy k' b hk', fun M => ?_⟩
  ext i j
  rw [matY_apply σ yt yb hy]
  rfl
