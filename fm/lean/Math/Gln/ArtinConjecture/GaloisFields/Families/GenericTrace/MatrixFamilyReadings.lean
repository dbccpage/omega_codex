import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ReadingsExtensionStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_gen
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace ArtinGalois.Fam.F8t_gen
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem rank_mem {L : Type} [Field L] (y : bT D c →+* L) (hy0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → y t = 0)
    (rk : ℕ → ℕ) (h : ∃ r, y (ind {n | rk n = r}) = 1) : {n | rk n = rankAtPoint y rk} ∈ NatHyperfilter₂ := by
  have e : rankAtPoint y rk = Nat.find h := dif_pos h
  have hs := Nat.find_spec h
  rw [e]
  by_contra hn
  have hc : {n | rk n = Nat.find h}ᶜ ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ) :=
    (Ultrafilter.compl_mem_iff_notMem).2 hn
  have h0 : y (ind {n | rk n = Nat.find h}) = 0 := by
    apply hy0
    refine Filter.mem_of_superset hc fun n hn => ?_
    have hn' : ¬ rk n = Nat.find h := hn
    simp only [Set.mem_ofPred_eq]
    unfold ind bT.at
    simp only [Set.mem_ofPred_eq, ite_eq_right_iff]
    intro h'
    exact absurd h' hn'
  rw [h0] at hs
  exact zero_ne_one hs

theorem rankAtPoint_eq_zero {L : Type} [Field L] (y : bT D c →+* L) (rk : ℕ → ℕ) (h : ¬ ∃ r, y (ind {n | rk n = r}) = 1) :
    rankAtPoint y rk = 0 := dif_neg h

theorem sum_pad {R : Type} [CommRing R] {x1 x2 x3 a b e : ℕ} (h1 : x1 = a) (h2 : x2 = b) (h3 : x3 = e)
    (P : Matrix (Fin x3) (Fin x2) R) (Q : Matrix (Fin x2) (Fin x1) R) (p : Fin e) (q : Fin a) :
    ∑ k : Fin b, (if h : p.val < x3 ∧ k.val < x2 then P ⟨p, h.1⟩ ⟨k, h.2⟩ else 0) *
      (if h : k.val < x2 ∧ q.val < x1 then Q ⟨k, h.1⟩ ⟨q, h.2⟩ else 0) =
    (if h : p.val < x3 ∧ q.val < x1 then (P * Q) ⟨p, h.1⟩ ⟨q, h.2⟩ else 0) := by
  subst h1 h2 h3
  simp [Matrix.mul_apply]

theorem matrixFamilyImage_congr {A : Type} [CommRing A] {R : ℕ → Type} [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* A)
    (hl : ∀ s : ∀ n, R n, (∀ᶠ n in NatHyperfilter₂, s n = 0) → l s = 0) {rk rk' : ℕ → ℕ} (a b : ℕ)
    (M M' : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (R n)) (h : ∀ᶠ n in NatHyperfilter₂, M n = M' n) :
    matrixFamilyImage l a b M = matrixFamilyImage l a b M' := by
  ext p q
  simp only [matrixFamilyImage]
  rw [← sub_eq_zero, ← map_sub]
  apply hl
  filter_upwards [h] with n hn
  simp [hn]

theorem matrixFamilyImage_mul {A : Type} [CommRing A] {R : ℕ → Type} [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* A)
    (hl : ∀ s : ∀ n, R n, (∀ᶠ n in NatHyperfilter₂, s n = 0) → l s = 0) {r1 r2 r3 : ℕ → ℕ} {a b e : ℕ}
    (hr : ∀ᶠ n in NatHyperfilter₂, r1 n = a ∧ r2 n = b ∧ r3 n = e)
    (P : ∀ n, Matrix (Fin (r3 n)) (Fin (r2 n)) (R n)) (Q : ∀ n, Matrix (Fin (r2 n)) (Fin (r1 n)) (R n)) :
    matrixFamilyImage l b e P * matrixFamilyImage l a b Q = matrixFamilyImage l a e (fun n => P n * Q n) := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [matrixFamilyImage, ← map_mul, ← map_sum]
  rw [← sub_eq_zero, ← map_sub]
  apply hl
  filter_upwards [hr] with n hn
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [Pi.mul_apply]
  rw [sum_pad hn.1 hn.2.1 hn.2.2 (P n) (Q n) p q, sub_self]

theorem matrixAtPoint_eq_matrixFamilyImage {L : Type} [Field L] (y : bT D c →+* L) {R : ℕ → Type} [∀ n, CommRing (R n)]
    (ιn : ∀ n, LevelWeightDiamondAlgebra D c n → R n) (hι0 : ∀ n, ιn n 0 = 0) (l : (∀ n, R n) →+* L)
    (hly : ∀ s : bS D c, l (fun n => ιn n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) = y (levelwiseAlgebraMap D c s))
    {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint y M = matrixFamilyImage l (rankAtPoint y rk) (rankAtPoint y rk') (fun n => (M n).map (ιn n)) := by
  ext p q
  have hs := hly (show ∀ n, LevelWeightDiamondAlgebra D c n from fun n =>
    if h : p.val < rk' n ∧ q.val < rk n then M n ⟨p, h.1⟩ ⟨q, h.2⟩ else 0)
  unfold matrixFamilyAtPoint matrixFamilyImage
  rw [show (show bT D c from fun n => if h : p.val < rk' n ∧ q.val < rk n then
      algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨p, h.1⟩ ⟨q, h.2⟩) else 0) = levelwiseAlgebraMap D c (show ∀ n, LevelWeightDiamondAlgebra D c n from fun n =>
      if h : p.val < rk' n ∧ q.val < rk n then M n ⟨p, h.1⟩ ⟨q, h.2⟩ else 0) from ?_, ← hs]
  · congr 1
    funext n
    by_cases hh : p.val < rk' n ∧ q.val < rk n
    · simp only [dif_pos hh, Matrix.map_apply]
    · simp only [dif_neg hh, hι0]
  · funext n
    show _ = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)
      (if h : p.val < rk' n ∧ q.val < rk n then M n ⟨p, h.1⟩ ⟨q, h.2⟩ else 0)
    by_cases hh : p.val < rk' n ∧ q.val < rk n
    · simp only [dif_pos hh]
    · simp only [dif_neg hh, map_zero]

theorem chainAt_of_read (C : Cx D c H) (i : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (hy0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → y t = 0)
    {R : ℕ → Type} [∀ n, CommRing (R n)] (ιn : ∀ n, LevelWeightDiamondAlgebra D c n → R n) (hι0 : ∀ n, ιn n 0 = 0) (l : (∀ n, R n) →+* L)
    (hl0 : ∀ s : ∀ n, R n, (∀ᶠ n in NatHyperfilter₂, s n = 0) → l s = 0)
    (hly : ∀ s : bS D c, l (fun n => ιn n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) = y (levelwiseAlgebraMap D c s))
    (U : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n))
    (hU : ∀ᶠ n in NatHyperfilter₂, ∃ u2 : Matrix (Fin (C.rk n (i + 1))) (Fin (C.rk n (i + 1))) (R n),
      (C.d n i).map (ιn n) * U n = u2 * (C.d n i).map (ιn n)) :
    ChainAt C i y (matrixFamilyImage l _ _ U) := by
  intro x hx
  have hx' : matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ x = 0 := hx
  show matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ (matrixFamilyImage l _ _ U *ᵥ x) = 0
  by_cases ha : ∃ r, y (ind {n | C.rk n i = r}) = 1
  · by_cases hb : ∃ r, y (ind {n | C.rk n (i + 1) = r}) = 1
    · have hma := rank_mem y hy0 _ ha
      have hmb := rank_mem y hy0 _ hb
      let u2 : ∀ n, Matrix (Fin (C.rk n (i + 1))) (Fin (C.rk n (i + 1))) (R n) := fun n =>
        if h : ∃ u2 : Matrix (Fin (C.rk n (i + 1))) (Fin (C.rk n (i + 1))) (R n),
          (C.d n i).map (ιn n) * U n = u2 * (C.d n i).map (ιn n) then h.choose else 0
      have m1 := matrixFamilyImage_mul l hl0 (r1 := fun n => C.rk n i) (r2 := fun n => C.rk n i) (r3 := fun n => C.rk n (i + 1))
        (a := rankAtPoint y fun n => C.rk n i) (b := rankAtPoint y fun n => C.rk n i) (e := rankAtPoint y fun n => C.rk n (i + 1))
        (by filter_upwards [hma, hmb] with n h1 h2; exact ⟨h1, h1, h2⟩) (fun n => (C.d n i).map (ιn n)) U
      have m2 := matrixFamilyImage_mul l hl0 (r1 := fun n => C.rk n i) (r2 := fun n => C.rk n (i + 1)) (r3 := fun n => C.rk n (i + 1))
        (a := rankAtPoint y fun n => C.rk n i) (b := rankAtPoint y fun n => C.rk n (i + 1)) (e := rankAtPoint y fun n => C.rk n (i + 1))
        (by filter_upwards [hma, hmb] with n h1 h2; exact ⟨h1, h2, h2⟩) u2 (fun n => (C.d n i).map (ιn n))
      have key : (matrixFamilyAtPoint y (fun n => C.d n i) : Matrix _ _ L) *
          (matrixFamilyImage l (rankAtPoint y fun n => C.rk n i) (rankAtPoint y fun n => C.rk n i) U : Matrix _ _ L) =
          (matrixFamilyImage l (rankAtPoint y fun n => C.rk n (i + 1)) (rankAtPoint y fun n => C.rk n (i + 1)) u2 : Matrix _ _ L) *
          (matrixFamilyAtPoint y (fun n => C.d n i) : Matrix _ _ L) := by
        rw [matrixAtPoint_eq_matrixFamilyImage y ιn hι0 l hly, m1, m2]
        apply matrixFamilyImage_congr l hl0
        filter_upwards [hU] with n hn
        simp only [u2, dif_pos hn]
        exact hn.choose_spec
      rw [Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
    · have e0 := rankAtPoint_eq_zero y _ hb
      funext j
      have hj := j.isLt
      omega
  · have e0 := rankAtPoint_eq_zero y _ ha
    have : x = 0 := funext fun j => by have hj := j.isLt; omega
    rw [this, Matrix.mulVec_zero, Matrix.mulVec_zero]

theorem bdAt_of_read (C : Cx D c H) (m : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (hy0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → y t = 0)
    {R : ℕ → Type} [∀ n, CommRing (R n)] (ιn : ∀ n, LevelWeightDiamondAlgebra D c n → R n) (hι0 : ∀ n, ιn n 0 = 0) (l : (∀ n, R n) →+* L)
    (hl0 : ∀ s : ∀ n, R n, (∀ᶠ n in NatHyperfilter₂, s n = 0) → l s = 0)
    (hly : ∀ s : bS D c, l (fun n => ιn n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) = y (levelwiseAlgebraMap D c s))
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (R n))
    (hU : ∀ᶠ n in NatHyperfilter₂, ∃ u0 : Matrix (Fin (C.rk n m)) (Fin (C.rk n m)) (R n),
      U n * (C.d n m).map (ιn n) = (C.d n m).map (ιn n) * u0) :
    ∀ x ∈ C.Bc y (m + 1), matrixFamilyImage l (rankAtPoint y fun n => C.rk n (m + 1)) (rankAtPoint y fun n => C.rk n (m + 1)) U *ᵥ x ∈
      C.Bc y (m + 1) := by
  intro x hx
  obtain ⟨z, rfl⟩ := hx
  show _ ∈ LinearMap.range (matrixFamilyAtPoint y fun n => C.d n m).mulVecLin
  by_cases ha : ∃ r, y (ind {n | C.rk n m = r}) = 1
  · by_cases hb : ∃ r, y (ind {n | C.rk n (m + 1) = r}) = 1
    · have hma := rank_mem y hy0 _ ha
      have hmb := rank_mem y hy0 _ hb
      let u0 : ∀ n, Matrix (Fin (C.rk n m)) (Fin (C.rk n m)) (R n) := fun n =>
        if h : ∃ u0 : Matrix (Fin (C.rk n m)) (Fin (C.rk n m)) (R n),
          U n * (C.d n m).map (ιn n) = (C.d n m).map (ιn n) * u0 then h.choose else 0
      have m1 := matrixFamilyImage_mul l hl0 (r1 := fun n => C.rk n m) (r2 := fun n => C.rk n (m + 1)) (r3 := fun n => C.rk n (m + 1))
        (a := rankAtPoint y fun n => C.rk n m) (b := rankAtPoint y fun n => C.rk n (m + 1)) (e := rankAtPoint y fun n => C.rk n (m + 1))
        (by filter_upwards [hma, hmb] with n h1 h2; exact ⟨h1, h2, h2⟩) U (fun n => (C.d n m).map (ιn n))
      have m2 := matrixFamilyImage_mul l hl0 (r1 := fun n => C.rk n m) (r2 := fun n => C.rk n m) (r3 := fun n => C.rk n (m + 1))
        (a := rankAtPoint y fun n => C.rk n m) (b := rankAtPoint y fun n => C.rk n m) (e := rankAtPoint y fun n => C.rk n (m + 1))
        (by filter_upwards [hma, hmb] with n h1 h2; exact ⟨h1, h1, h2⟩) (fun n => (C.d n m).map (ιn n)) u0
      have key : (matrixFamilyImage l (rankAtPoint y fun n => C.rk n (m + 1)) (rankAtPoint y fun n => C.rk n (m + 1)) U : Matrix _ _ L) *
          (matrixFamilyAtPoint y (fun n => C.d n m) : Matrix _ _ L) =
          (matrixFamilyAtPoint y (fun n => C.d n m) : Matrix _ _ L) *
          (matrixFamilyImage l (rankAtPoint y fun n => C.rk n m) (rankAtPoint y fun n => C.rk n m) u0 : Matrix _ _ L) := by
        rw [matrixAtPoint_eq_matrixFamilyImage y ιn hι0 l hly, m1, m2]
        apply matrixFamilyImage_congr l hl0
        filter_upwards [hU] with n hn
        simp only [u0, dif_pos hn]
        exact hn.choose_spec
      refine ⟨matrixFamilyImage l (rankAtPoint y fun n => C.rk n m) (rankAtPoint y fun n => C.rk n m) u0 *ᵥ z, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ← key, ← Matrix.mulVec_mulVec]
    · have e0 := rankAtPoint_eq_zero y _ hb
      refine ⟨0, ?_⟩
      funext j
      have hj := j.isLt
      omega
  · have e0 := rankAtPoint_eq_zero y _ ha
    have : z = 0 := funext fun j => by have hj := j.isLt; omega
    refine ⟨0, ?_⟩
    simp only [Matrix.mulVecLin_apply, this, Matrix.mulVec_zero]

end ArtinGaloisProofs.F8t_gen
