import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.FiniteLevelHomotopy
open ArtinGalois ArtinGalois.Fam
open scoped Classical

section tr
variable {A' L : Type} [CommRing A'] [CommRing L] (yb : A' →+* L)

def tr {a b a' b' : Type} (e1 : a' ≃ a) (e0 : b' ≃ b) (M : Matrix a b A') : Matrix a' b' L :=
  (M.map yb).submatrix e1 e0

lemma tr_mul {a b c' a' b' c'' : Type} [Fintype b] [Fintype b'] (e1 : a' ≃ a) (e0 : b' ≃ b) (e2 : c'' ≃ c')
    (M : Matrix a b A') (N : Matrix b c' A') : tr yb e1 e2 (M * N) = tr yb e1 e0 M * tr yb e0 e2 N := by
  unfold tr; rw [Matrix.map_mul, Matrix.submatrix_mul_equiv]

lemma tr_sub {a b a' b' : Type} (e1 : a' ≃ a) (e0 : b' ≃ b) (M N : Matrix a b A') :
    tr yb e1 e0 (M - N) = tr yb e1 e0 M - tr yb e1 e0 N := by
  ext i j; simp [tr]

lemma tr_add {a b a' b' : Type} (e1 : a' ≃ a) (e0 : b' ≃ b) (M N : Matrix a b A') :
    tr yb e1 e0 (M + N) = tr yb e1 e0 M + tr yb e1 e0 N := by
  ext i j; simp [tr]

lemma tr_smul {a b a' b' : Type} (e1 : a' ≃ a) (e0 : b' ≃ b) (x : A') (M : Matrix a b A') :
    tr yb e1 e0 (x • M) = yb x • tr yb e1 e0 M := by
  ext i j; simp [tr]

lemma tr_zero {a b a' b' : Type} (e1 : a' ≃ a) (e0 : b' ≃ b) : tr yb e1 e0 (0 : Matrix a b A') = 0 := by
  ext i j; simp [tr]

lemma tr_one {a a' : Type} [DecidableEq a] [DecidableEq a'] (e1 : a' ≃ a) :
    tr yb e1 e1 (1 : Matrix a a A') = 1 := by
  unfold tr; rw [Matrix.map_one yb (map_zero yb) (map_one yb), Matrix.submatrix_one_equiv]
end tr

variable {B : Base} {D : Datum B} {c : Coef B}

lemma levelwiseAlgebraMap_apply (x : bS D c) (n : ℕ) : levelwiseAlgebraMap D c x n = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (x n) := rfl

lemma ind_eq (X : Set ℕ) : levelwiseAlgebraMap D c (levelIndicator X) = ind X := by
  funext n; rw [levelwiseAlgebraMap_apply]
  by_cases h : n ∈ X
  · simp [levelIndicator, ind, h]
  · simp [levelIndicator, ind, h]

lemma ind_mul (X Y : Set ℕ) : (ind X : bT D c) * ind Y = ind (X ∩ Y) := by
  funext n
  show (ind X : bT D c) n * (ind Y : bT D c) n = (ind (X ∩ Y) : bT D c) n
  simp only [ind]
  by_cases hx : n ∈ X <;> by_cases hy : n ∈ Y <;> simp [hx, hy]

lemma rankAtPoint_eq_of_const_on {L : Type} [Field L] (yt : bT D c →+* L) (X : Set ℕ) (hX : yt (ind X) = 1) (rk : ℕ → ℕ) (R : ℕ)
    (hR : ∀ n ∈ X, rk n = R) : rankAtPoint yt rk = R := by
  have h2 : yt (ind {n | rk n = R}) = 1 := by
    have e : ind {n | rk n = R} * ind X = (ind X : bT D c) := by
      rw [ind_mul]; congr 1; ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hR n h, h⟩⟩
    have := congrArg yt e; rw [map_mul, hX, mul_one] at this; exact this
  have h1 : ∀ r', yt (ind {n | rk n = r'}) = 1 → r' = R := by
    intro r' hr'
    by_contra hne
    have e : ind {n | rk n = r'} * ind X = (ind ∅ : bT D c) := by
      rw [ind_mul]; congr 1; ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h hn; exact hne (h.symm.trans (hR n hn))
    have h0 : (ind ∅ : bT D c) = 0 := by
      funext n; show (ind ∅ : bT D c) n = 0; simp [ind]
    have := congrArg yt e; rw [map_mul, hr', hX, mul_one, h0, map_zero] at this; exact one_ne_zero this
  unfold rankAtPoint; rw [dif_pos ⟨R, h2⟩]
  apply h1
  convert Nat.find_spec (⟨R, h2⟩ : ∃ r, yt (ind {n | rk n = r}) = 1)

def ent {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (i j : ℕ) : bS D c :=
  fun n => if h : i < rk' n ∧ j < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma matS_apply {A' : Type} [CommRing A'] (s' : bS D c →+* A') {rk rk' : ℕ → ℕ} (a b : ℕ)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (i : Fin b) (j : Fin a) :
    matrixFamilyInAlgebra s' a b M i j = s' (ent M i j) := rfl

lemma matrixAtPoint_apply {L : Type} [Field L] (yt : bT D c →+* L) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (i : Fin (rankAtPoint yt rk')) (j : Fin (rankAtPoint yt rk)) :
    matrixFamilyAtPoint yt M i j = yt (levelwiseAlgebraMap D c (ent M i j)) := by
  show yt _ = yt _
  congr 1; funext n; rw [levelwiseAlgebraMap_apply]
  show _ = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (if h : (i : ℕ) < rk' n ∧ (j : ℕ) < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
  by_cases h : (i : ℕ) < rk' n ∧ (j : ℕ) < rk n
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, map_zero]

lemma reading {A' L : Type} [CommRing A'] [Field L] (s' : bS D c →+* A') (θ : bT D c →+* A')
    (hθ : θ.comp (levelwiseAlgebraMap D c) = s') (yb : A' →+* L) (yt : bT D c →+* L) (hyt : yt = yb.comp θ) {rk rk' : ℕ → ℕ}
    (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (ha : rankAtPoint yt rk = a) (hb : rankAtPoint yt rk' = b) :
    matrixFamilyAtPoint yt M = tr yb (finCongr hb) (finCongr ha) (matrixFamilyInAlgebra s' a b M) := by
  subst hyt hθ
  ext i j
  rw [matrixAtPoint_apply]
  show _ = yb (matrixFamilyInAlgebra (θ.comp (levelwiseAlgebraMap D c)) a b M (finCongr hb i) (finCongr ha j))
  rw [matS_apply, finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]
  rfl

lemma map_eq_of_eqOn_of_map_indicator_eq_one {A' : Type} [CommRing A'] (s' : bS D c →+* A') (X : Set ℕ) (hX : s' (levelIndicator X) = 1) (x y : bS D c)
    (h : ∀ n ∈ X, x n = y n) : s' x = s' y := by
  have e : x * levelIndicator X = y * levelIndicator X := by
    funext n
    show x n * (levelIndicator X : bS D c) n = y n * (levelIndicator X : bS D c) n
    by_cases hn : n ∈ X
    · rw [h n hn]
    · show x n * (if n ∈ X then 1 else 0) = y n * (if n ∈ X then 1 else 0)
      rw [if_neg hn, mul_zero, mul_zero]
  have := congrArg s' e; rwa [map_mul, map_mul, hX, mul_one, mul_one] at this

lemma bS_sum_mul_apply (b : ℕ) (f g : Fin b → bS D c) (n : ℕ) :
    (∑ l, f l * g l : bS D c) n = ∑ l, (f l n) * (g l n) :=
  by exact Finset.sum_apply n Finset.univ (fun l => f l * g l)

lemma matS_mul {A' : Type} [CommRing A'] (s' : bS D c →+* A') (X : Set ℕ) (hX : s' (levelIndicator X) = 1)
    {rk1 rkm rk2 : ℕ → ℕ} (a b e : ℕ) (hb : ∀ n ∈ X, rkm n = b)
    (M : ∀ n, Matrix (Fin (rk2 n)) (Fin (rkm n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (rkm n)) (Fin (rk1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra s' a e (fun n => M n * N n) = matrixFamilyInAlgebra s' b e M * matrixFamilyInAlgebra s' a b N := by
  ext i j
  rw [Matrix.mul_apply, matS_apply]
  simp only [matS_apply]
  rw [← Finset.sum_congr rfl (fun (l : Fin b) _ => map_mul s' (ent M (i : ℕ) (l : ℕ)) (ent N (l : ℕ) (j : ℕ))), ← map_sum]
  apply map_eq_of_eqOn_of_map_indicator_eq_one s' X hX
  intro n hn
  refine Eq.trans ?_ (bS_sum_mul_apply b _ _ n).symm
  obtain rfl := hb n hn
  show (if h : (i : ℕ) < rk2 n ∧ (j : ℕ) < rk1 n then (M n * N n) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) =
    ∑ l : Fin (rkm n), ent M i l n * ent N l j n
  by_cases hij : (i : ℕ) < rk2 n ∧ (j : ℕ) < rk1 n
  · rw [dif_pos hij]
    refine (Matrix.mul_apply).trans ?_
    apply Finset.sum_congr rfl
    intro l _
    show _ = (if h : (i : ℕ) < rk2 n ∧ (l : ℕ) < rkm n then M n ⟨i, h.1⟩ ⟨l, h.2⟩ else 0) *
      (if h : (l : ℕ) < rkm n ∧ (j : ℕ) < rk1 n then N n ⟨l, h.1⟩ ⟨j, h.2⟩ else 0)
    rw [dif_pos ⟨hij.1, l.isLt⟩, dif_pos ⟨l.isLt, hij.2⟩]
  · rw [dif_neg hij]
    symm
    apply Finset.sum_eq_zero
    intro l _
    show (if h : (i : ℕ) < rk2 n ∧ (l : ℕ) < rkm n then M n ⟨i, h.1⟩ ⟨l, h.2⟩ else 0) *
      (if h : (l : ℕ) < rkm n ∧ (j : ℕ) < rk1 n then N n ⟨l, h.1⟩ ⟨j, h.2⟩ else 0) = 0
    by_cases hi : (i : ℕ) < rk2 n
    · have hj : ¬ (j : ℕ) < rk1 n := fun hj => hij ⟨hi, hj⟩
      rw [dif_neg (show ¬ ((l : ℕ) < rkm n ∧ (j : ℕ) < rk1 n) from fun h => hj h.2), mul_zero]
    · rw [dif_neg (show ¬ ((i : ℕ) < rk2 n ∧ (l : ℕ) < rkm n) from fun h => hi h.1), zero_mul]

lemma matS_sub {A' : Type} [CommRing A'] (s' : bS D c →+* A') {rk rk' : ℕ → ℕ} (a b : ℕ)
    (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra s' a b (fun n => M n - N n) = matrixFamilyInAlgebra s' a b M - matrixFamilyInAlgebra s' a b N := by
  ext i j
  simp only [matrixFamilyInAlgebra, Matrix.sub_apply]
  refine Eq.trans ?_ (map_sub s' _ _); congr 1; funext n
  show _ = (if h : (i : ℕ) < rk' n ∧ (j : ℕ) < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) -
    (if h : (i : ℕ) < rk' n ∧ (j : ℕ) < rk n then N n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
  split_ifs <;> simp

lemma matS_add {A' : Type} [CommRing A'] (s' : bS D c →+* A') {rk rk' : ℕ → ℕ} (a b : ℕ)
    (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra s' a b (fun n => M n + N n) = matrixFamilyInAlgebra s' a b M + matrixFamilyInAlgebra s' a b N := by
  ext i j
  simp only [matrixFamilyInAlgebra, Matrix.add_apply]
  refine Eq.trans ?_ (map_add s' _ _); congr 1; funext n
  show _ = (if h : (i : ℕ) < rk' n ∧ (j : ℕ) < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) +
    (if h : (i : ℕ) < rk' n ∧ (j : ℕ) < rk n then N n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
  split_ifs <;> simp

end ArtinGaloisProofs.FiniteLevelHomotopy
