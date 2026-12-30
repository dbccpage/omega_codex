import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f6_61
open ArtinGalois.Fam

def ext {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') {r r' : ℕ} (a b : ℕ) (M : Matrix (Fin r') (Fin r) R) :
    Matrix (Fin b) (Fin a) R' :=
  Matrix.of fun i j => if h : i.val < r' ∧ j.val < r then g (M ⟨i, h.1⟩ ⟨j, h.2⟩) else 0

theorem ext_mul {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') {r r' r'' : ℕ} {a b c : ℕ} (hb : r' ≤ b)
    (M : Matrix (Fin r'') (Fin r') R) (N : Matrix (Fin r') (Fin r) R) :
    ext g a c (M * N) = ext g b c M * ext g a b N := by
  ext i j
  simp only [ext, Matrix.of_apply, Matrix.mul_apply]
  by_cases h : i.val < r'' ∧ j.val < r
  · rw [dif_pos h, map_sum]
    refine Fintype.sum_of_injective (Fin.castLE hb) (Fin.castLE_injective hb) _ _ (fun k hk => ?_) fun k => ?_
    · have : ¬ k.val < r' := fun hk' => hk ⟨⟨k.val, hk'⟩, Fin.ext rfl⟩
      simp [this]
    · simp [h.1, h.2]
  · rw [dif_neg h, eq_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases not_and_or.1 h with h | h <;> simp [h]

variable {B : Base} {D : Datum B} {c : Coef B}

def paddedMatrixFamily {rk rk' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    Matrix (Fin b) (Fin a) (bT D c) :=
  Matrix.of fun i j => show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n => ext (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) a b (M n) i j

theorem pad_map {rk rk' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (n : ℕ) :
    (paddedMatrixFamily a b M).map (evN n) = ext (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) a b (M n) := rfl

theorem mat_ext {a b : ℕ} {M N : Matrix (Fin b) (Fin a) (bT D c)} (h : ∀ n, M.map (evN n) = N.map (evN n)) : M = N :=
  Matrix.ext fun i j => funext fun n => congrFun (congrFun (h n) i) j

theorem pad_mul {rk rk' rk'' : ℕ → ℕ} {a b e : ℕ} (hb : ∀ n, rk' n ≤ b)
    (M : ∀ n, Matrix (Fin (rk'' n)) (Fin (rk' n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    paddedMatrixFamily a e (fun n => M n * N n) = paddedMatrixFamily b e M * paddedMatrixFamily a b N :=
  mat_ext fun n => by rw [Matrix.map_mul, pad_map, pad_map, pad_map]; exact ext_mul _ (hb n) _ _

theorem pad_add {rk rk' : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    paddedMatrixFamily a b (fun n => M n + N n) = paddedMatrixFamily a b M + paddedMatrixFamily a b N :=
  mat_ext fun n => by
    rw [Matrix.map_add _ (map_add (evN n)), pad_map, pad_map, pad_map]
    ext i j
    simp only [ext, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp

theorem pad_sub {rk rk' : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    paddedMatrixFamily a b (fun n => M n - N n) = paddedMatrixFamily a b M - paddedMatrixFamily a b N := by
  rw [eq_sub_iff_add_eq, ← pad_add]
  simp

theorem pad_zero {rk rk' : ℕ → ℕ} (a b : ℕ) :
    paddedMatrixFamily a b (fun n => (0 : Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) = 0 :=
  mat_ext fun n => by rw [pad_map, Matrix.map_zero _ (map_zero (evN n))]; ext i j; simp [ext]

variable {L : Type} [Field L] (y : bT D c →+* L)

omit [Field L] in
theorem ext_of_forall_eval_eq {x z : bT D c} (h : ∀ n, evN n x = evN n z) : x = z := funext h

omit [Field L] in
theorem ind_pos {A : Set ℕ} {n : ℕ} (h : n ∈ A) : evN n (ind (D := D) (c := c) A) = 1 := by
  show @ite (AbstractLevelHeckeAlgebra D c n) _ (Classical.propDecidable _) 1 0 = 1
  exact if_pos h

omit [Field L] in
theorem ind_neg {A : Set ℕ} {n : ℕ} (h : n ∉ A) : evN n (ind (D := D) (c := c) A) = 0 := by
  show @ite (AbstractLevelHeckeAlgebra D c n) _ (Classical.propDecidable _) 1 0 = 0
  exact if_neg h

theorem y_ind {rk : ℕ → ℕ} {R : ℕ} (h : ∀ n, rk n ≤ R) :
    y (ind {n | rk n = rankAtPoint y rk}) = 1 ∧ rankAtPoint y rk ≤ R := by
  have hs : ∑ r ∈ Finset.range (R + 1), ind (D := D) (c := c) {n | rk n = r} = 1 := by
    refine ext_of_forall_eval_eq fun n => ?_
    rw [map_sum, map_one, Finset.sum_eq_single (rk n)]
    · exact ind_pos rfl
    · intro r _ hr; exact ind_neg fun h => hr h.symm
    · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (h n))) hn
  have hid : ∀ r, y (ind {n | rk n = r}) = 0 ∨ y (ind {n | rk n = r}) = 1 := by
    intro r
    refine IsIdempotentElem.iff_eq_zero_or_one.1 ?_
    show _ * _ = _
    rw [← map_mul]
    congr 1
    refine ext_of_forall_eval_eq fun n => ?_
    rw [map_mul]
    by_cases h : rk n = r
    · rw [ind_pos (show n ∈ {n | rk n = r} from h), one_mul]
    · rw [ind_neg (show n ∉ {n | rk n = r} from h), zero_mul]
  obtain ⟨r, hr, hr1⟩ : ∃ r ≤ R, y (ind {n | rk n = r}) = 1 := by
    by_contra hne
    have := congrArg y hs
    rw [map_sum, map_one, Finset.sum_eq_zero fun r hr => (hid r).resolve_right fun h1 =>
      hne ⟨r, Nat.le_of_lt_succ (Finset.mem_range.1 hr), h1⟩] at this
    exact zero_ne_one this
  have hex : ∃ r, y (ind {n | rk n = r}) = 1 := ⟨r, hr1⟩
  unfold rankAtPoint
  rw [dif_pos hex]
  exact ⟨Nat.find_spec hex, (Nat.find_min' hex hr1).trans hr⟩

theorem y_eq {rk : ℕ → ℕ} {R : ℕ} (h : ∀ n, rk n ≤ R) {s t : bT D c} (hst : ∀ n, rk n = rankAtPoint y rk → s.at n = t.at n) :
    y s = y t := by
  have e : s * ind {n | rk n = rankAtPoint y rk} = t * ind {n | rk n = rankAtPoint y rk} := by
    refine ext_of_forall_eval_eq fun n => ?_
    rw [map_mul, map_mul]
    by_cases hn : rk n = rankAtPoint y rk
    · rw [show evN n s = evN n t from hst n hn]
    · rw [ind_neg (show n ∉ {n | rk n = rankAtPoint y rk} from hn), mul_zero, mul_zero]
  have := congrArg y e
  rwa [map_mul, map_mul, (y_ind y h).1, mul_one, mul_one] at this

def ev0 {r : ℕ} (R : ℕ) (x : Fin r → L) : Fin R → L := fun a => if h : a.val < r then x ⟨a, h⟩ else 0

theorem extendByZero_castLE {r R : ℕ} (h : r ≤ R) (x : Fin r → L) (a : Fin r) : ev0 R x (Fin.castLE h a) = x a := by
  simp [ev0]

theorem extendByZero_injective {r R : ℕ} (h : r ≤ R) {x x' : Fin r → L} (e : ev0 R x = ev0 R x') : x = x' :=
  funext fun a => by rw [← extendByZero_castLE h x a, e, extendByZero_castLE h]

theorem pad_mv {rk rk' : ℕ → ℕ} {a b : ℕ} (ha : ∀ n, rk n ≤ a) (hb : ∀ n, rk' n ≤ b)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (x : Fin (rankAtPoint y rk) → L) :
    (paddedMatrixFamily a b M).map y *ᵥ ev0 a x = ev0 b (matrixFamilyAtPoint y M *ᵥ x) := by
  funext i
  simp only [mulVec, dotProduct, ev0, Matrix.map_apply]
  by_cases hi : i.val < rankAtPoint y rk'
  · rw [dif_pos hi]
    symm
    refine Fintype.sum_of_injective (Fin.castLE (y_ind y ha).2) (Fin.castLE_injective _) _ _ (fun k hk => ?_) fun k => ?_
    · have : ¬ k.val < rankAtPoint y rk := fun hk' => hk ⟨⟨k.val, hk'⟩, Fin.ext rfl⟩
      simp [this]
    · simp only [Fin.val_castLE, Fin.is_lt, dite_true]; rfl
  · rw [dif_neg hi]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : y (paddedMatrixFamily a b M i k) = 0 := by
      rw [← map_zero y]
      refine y_eq y hb fun n hn => ?_
      show dite _ _ _ = (0 : AbstractLevelHeckeAlgebra D c n)
      rw [dif_neg fun h => hi (hn ▸ h.1)]
    simp [h0]

theorem pad_one {rk : ℕ → ℕ} {a : ℕ} (ha : ∀ n, rk n ≤ a) (v : Fin a → L) :
    (paddedMatrixFamily a a fun n => (1 : Matrix (Fin (rk n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))).map y *ᵥ v =
      ev0 a (fun i : Fin (rankAtPoint y rk) => v (Fin.castLE (y_ind y ha).2 i)) := by
  funext i
  simp only [mulVec, dotProduct, ev0, Matrix.map_apply]
  have e : ∀ k, y (paddedMatrixFamily a a (fun n => (1 : Matrix (Fin (rk n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) i k) =
      if i.val < rankAtPoint y rk ∧ i = k then 1 else 0 := by
    intro k
    split_ifs with h
    · rw [← map_one y]
      refine y_eq y ha fun n hn => ?_
      obtain ⟨h1, rfl⟩ := h
      show dite _ _ _ = (1 : AbstractLevelHeckeAlgebra D c n)
      rw [dif_pos ⟨hn ▸ h1, hn ▸ h1⟩]
      exact (congrArg _ (Matrix.one_apply_eq _)).trans (map_one _)
    · rw [← map_zero y]
      refine y_eq y ha fun n hn => ?_
      show dite _ _ _ = (0 : AbstractLevelHeckeAlgebra D c n)
      split_ifs with h'
      · refine (congrArg _ (Matrix.one_apply_ne fun hh => h ⟨hn ▸ h'.1, Fin.ext ?_⟩)).trans (map_zero _)
        exact Fin.mk.inj hh
      · rfl
  simp only [e]
  by_cases hi : i.val < rankAtPoint y rk
  · simp [hi]
  · simp [hi]

end ArtinGaloisProofs.f6_61
