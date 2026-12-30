import Gln.ArtinConjecture.SolubleLayers.GaussianForms.GrassmannianForms
namespace ArtinSoluble.Lin
open Matrix
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {ι m p q : Type} [Fintype m] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq p] [DecidableEq q]

def flipAt (s : m → ι) (T : ι → Bool) (w : Matrix m m K) : Matrix m m K := of fun a c => if T (s a) then w c a else w a c

theorem rankOne_slot (S : Set m) (A : m → m → m → m → K) (hd : ∀ i a c, A i i a c = if i = a ∧ i = c then 1 else 0)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, ∀ (a b c d) (u u' v v' : K),
      let N := fun a c => u * v * A i j a c + u * v' * A i l a c + u' * v * A k j a c + u' * v' * A k l a c
      N a c * N b d = N a d * N b c) :
    ∃ (T : Bool) (d : m → K), (∀ i ∈ S, d i ≠ 0) ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ a c,
      A i j a c = if (if T then i = c ∧ j = a else i = a ∧ j = c) then d a / d c else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact ⟨true, 1, by simp, by simp⟩
  dsimp only at h
  have s1 : ∀ i ∈ S, ∀ j ∈ S, ∀ a c, i ≠ a → i ≠ c → A i j a c = 0 := fun i hi j hj a c e e' => by
    have p := h i hi j hj i hi i hi a i c i 1 0 1
    simp only [hd, e, e', and_self, and_true, and_false, if_true, if_false] at p
    linear_combination p 1 - p 0
  have s2 : ∀ i ∈ S, ∀ j ∈ S, ∀ a c, j ≠ a → j ≠ c → A i j a c = 0 := fun i hi j hj a c e e' => by
    have p := h i hi j hj j hj j hj a j c j 1
    simp only [hd, e, e', and_self, and_true, and_false, if_true, if_false] at p
    linear_combination p 1 1 0 - p 0 1 0
  have Z : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A i j i j * A i j j i = 0 := fun i hi j hj e => by
    linear_combination A i j i i * s1 i hi j hj j j e e - h i hi j hj i hi j hj i j i j 1 0 1 0
  have R : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → k ≠ j → ∀ a c, j ≠ a → j ≠ c →
      A i k a c = A i j a j * A j k j c + A i j j c * A j k a j := fun i hi j hj k hk e1 e2 a c e e' => by
    have p := h i hi j hj j hj k hk a j c j
    simp only [hd, e, e', and_self, and_true, and_false, if_true, if_false, s1 i hi j hj j j e1 e1, s2 j hj k hk j j e2 e2] at p
    linear_combination p 1 1 1 1 - p 1 0 1 1 - p 0 1 1 1 - p 1 1 1 0 - p 1 1 0 1 + p 1 0 1 0 + p 1 0 0 1 + p 0 1 1 0 + p 0 1 0 1
  clear h
  have P : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A i j i j * A j i j i + A i j j i * A j i i j = 1 := fun i hi j hj e => by
    simpa [hd] using (R i hi j hj i hi e e i i e.symm e.symm).symm
  have T : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ k → A i k i k = A i j i j * A j k j k ∧ A i k k i = A i j j i * A j k k j := by
    intro i hi j hj k hk e
    rcases eq_or_ne i j with rfl | e1; · simp [hd]
    rcases eq_or_ne k j with rfl | e2; · simp [hd]
    rw [R i hi j hj k hk e1 e2 i k e1.symm e2.symm, R i hi j hj k hk e1 e2 k i e2.symm e1.symm,
      s1 i hi j hj j k e1 e, s1 i hi j hj k j e e1]; simp
  clear R
  have sup : ∀ i ∈ S, ∀ j ∈ S, ∀ a c, A i j a c ≠ 0 → (i = c ∧ j = a) ∨ (i = a ∧ j = c) := fun i hi j hj a c e => by
    have := s1 i hi j hj a c; have := s2 i hi j hj a c; have := hd i a c; clear T P Z s1 s2 hd; grind
  by_cases! H : ∀ i ∈ S, ∀ j ∈ S, A i j i j ≠ 0
  · have z := fun i hi j hj e => (mul_eq_zero.1 (Z i hi j hj e)).resolve_left (H i hi j hj)
    refine ⟨false, fun i => A i o i o, fun i hi => H i hi o ho, fun i hi j hj a c => ?_⟩
    simp only [Bool.false_eq_true, if_false]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [eq_div_iff (H j hj o ho)]
      rcases eq_or_ne i j with rfl | e1; · simp [hd]
      rcases eq_or_ne i o with rfl | e2; · simpa [hd, z i hi j hj e1] using P i hi j hj e1
      exact (T i hi j hj o ho e2).1.symm
    · by_contra n
      obtain ⟨rfl, rfl⟩ := (sup i hi j hj a c n).resolve_right e
      exact n (z i hi j hj fun h => e ⟨h, h.symm⟩)
  · have H : ∀ k ∈ S, ∀ l ∈ S, A k l l k ≠ 0 := by
      obtain ⟨i, hi, j, hj, H⟩ := H
      have e : i ≠ j := by rintro rfl; simp [hd] at H
      have p := P i hi j hj e
      rw [H, zero_mul, zero_add] at p
      intro k hk l hl
      rcases eq_or_ne k l with rfl | e1; · simp [hd]
      rw [(T i hi l hl j hj e).2, (T j hj k hk i hi e.symm).2] at p
      rw [(T k hk i hi l hl e1).2]
      exact mul_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one p)) (left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one p))
    have z := fun i hi j hj e => (mul_eq_zero.1 (Z i hi j hj e)).resolve_right (H i hi j hj)
    refine ⟨true, fun i => A o i i o, fun i hi => H o ho i hi, fun i hi j hj a c => ?_⟩
    simp only [if_true]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [eq_div_iff (H o ho i hi)]
      rcases eq_or_ne i j with rfl | e1; · simp [hd]
      rcases eq_or_ne j o with rfl | e2; · simpa [hd, z i hi j hj e1] using P i hi j hj e1
      rw [mul_comm]; exact (T o ho i hi j hj e2.symm).2.symm
    · by_contra n
      obtain ⟨rfl, rfl⟩ := (sup i hi j hj a c n).resolve_left e
      exact n (z i hi j hj fun h => e ⟨h, h.symm⟩)

theorem rankOne (s : m → ι) (L : Matrix m m K →ₗ[K] Matrix m m K) (hd : ∀ i, L (single i i 1) = single i i 1)
    (h : ∀ w x y, w = vecMulVec x y → Blk s s w → ∀ a b c d, L w a c * L w b d = L w a d * L w b c) :
    ∃ (T : ι → Bool) (d : m → K), (∀ i, d i ≠ 0) ∧ ∀ w, Blk s s w → L w = diagonal d * flipAt s T w * diagonal d⁻¹ := by
  choose T d d0 H using fun σ => rankOne_slot {i | s i = σ} (fun i j a c => L (single i j 1) a c)
    (fun i a c => by rw [hd]; rfl) (fun i hi j hj k hk l hl a b c d u u' v v' => by
      have B : ∀ {i j} (x : K), s i = σ → s j = σ → Blk s s (x • single i j (1 : K)) := fun x hi hj =>
        Blk.smul (fun a b e => by rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact e (hi.trans hj.symm)) x
      have := h _ (u • Pi.single i 1 + u' • Pi.single k 1) (v • Pi.single j 1 + v' • Pi.single l 1)
        (by simp only [add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul, ← single_eq_single_vecMulVec_single]; module)
        ((((B (u * v) hi hj).add (B (u * v') hi hl)).add (B (u' * v) hk hj)).add (B (u' * v') hk hl)) a b c d
      simpa only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using this)
  refine ⟨T, fun a => d (s a) a, fun a => d0 _ a rfl, fun w hw => ?_⟩
  ext a c
  have : ∀ i j, L (single i j (w i j)) a c =
      if (if T (s a) then i = c ∧ j = a else i = a ∧ j = c) then w i j * (d (s a) a / d (s c) c) else 0 := by
    intro i j
    by_cases e : s i = s j
    · rw [show single i j (w i j) = w i j • single i j (1 : K) by simp, map_smul, Matrix.smul_apply, H (s j) i e j rfl, smul_eq_mul]
      clear H h hd d0; grind
    · simp [hw i j e]
  conv_lhs => rw [matrix_eq_sum_single w]
  simp only [map_sum, Matrix.sum_apply, this, mul_diagonal, diagonal_mul, flipAt, of_apply]
  cases T (s a) <;> simp [ite_and] <;> ring

theorem eq_vecMulVec {D : Matrix p q K} (h : ∀ a b c d, D a c * D b d = D a d * D b c) : ∃ u v, D = vecMulVec u v := by
  by_cases! e : ∀ a c, D a c = 0
  · exact ⟨0, 0, by ext; simp [e]⟩
  · obtain ⟨b, d, e⟩ := e
    exact ⟨fun a => D a d, fun c => D b c / D b d, by ext a c; rw [vecMulVec_apply, ← mul_div_assoc, ← h]; field_simp⟩

theorem exists_leftInv {U : Matrix p m K} (h : Fintype.card m ≤ U.rank) : ∃ P : Matrix m p K, P * U = 1 := by
  obtain ⟨g, hg⟩ := (toLin' U).exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := (toLin' U).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at this
    change U.rank + _ = _ at this; omega))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by simpa using hg)⟩

theorem corner_left {N U : Matrix p m K} {P : Matrix m p K} (hP : P * U = 1) {δ : K} (hδ : δ ≠ 0)
    (h : ∀ P : Matrix m p K, P * U = 1 → (P * N).det = δ) : N = U * (P * N) := by
  have hu : IsUnit (P * N).det := (h P hP ▸ hδ).isUnit
  suffices (N - U * (P * N)) * (P * N)⁻¹ = 0 by
    have := congrArg (· * (P * N)) this
    simpa only [nonsing_inv_mul_cancel_right _ _ hu, Matrix.zero_mul, sub_eq_zero] using this
  have k : ∀ E : Matrix m p K, (1 + E * ((N - U * (P * N)) * (P * N)⁻¹)).det = 1 := fun E => by
    refine hu.mul_right_cancel ?_
    rw [← det_mul, Matrix.add_mul, Matrix.mul_assoc E, nonsing_inv_mul_cancel_right _ _ hu, one_mul, one_mul, h P hP,
      ← h (P + E * (1 - U * P)) (by simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, hP])]
    simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul]
  generalize (N - U * (P * N)) * (P * N)⁻¹ = M at k
  ext j i
  have := k (single i j 1)
  rw [single_eq_single_vecMulVec_single, vecMulVec_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow] at this
  simpa using this

theorem corner {G : Matrix p q K} {U : Matrix p m K} {V : Matrix m q K} {P : Matrix m p K} {Q : Matrix q m K}
    (hP : P * U = 1) (hQ : V * Q = 1) {δ : K} (hδ : δ ≠ 0)
    (h : ∀ (P : Matrix m p K) (Q : Matrix q m K), P * U = 1 → V * Q = 1 → (P * G * Q).det = δ)
    (h' : ∀ (P : Matrix (m ⊕ Unit) p K) (Q : Matrix q (m ⊕ Unit) K), (P * G * Q).det = 0) : G = U * (P * G * Q) * V := by
  have e1 := corner_left (N := G * Q) hP hδ fun P hP => by rw [← Matrix.mul_assoc, h P Q hP hQ]
  have e2 := congrArg transpose <| corner_left (N := (P * G)ᵀ) (P := Qᵀ) (U := Vᵀ) (by rw [← transpose_mul, hQ, transpose_one]) hδ fun Q hQ => by
    rw [← det_transpose, transpose_mul, transpose_transpose, h P _ hP (by simpa using congrArg transpose hQ)]
  simp only [transpose_mul, transpose_transpose] at e2
  let _ := invertibleOfIsUnitDet (P * G * Q) (h P Q hP hQ ▸ hδ).isUnit
  have e3 : G = G * Q * ⅟(P * G * Q) * (P * G) := by
    ext a b
    have k : ∀ M : Matrix p q K, M a b = (replicateRow Unit (Pi.single a (1 : K)) * M * replicateCol Unit (Pi.single b (1 : K)) : Matrix Unit Unit K) default default :=
      fun M => by simp [Matrix.mul_apply, Pi.single_apply]
    have := h' (fromRows P (replicateRow Unit (Pi.single a 1))) (fromCols Q (replicateCol Unit (Pi.single b 1)))
    rw [fromRows_mul, fromRows_mul_fromCols, det_fromBlocks₁₁, h P Q hP hQ, mul_eq_zero, or_iff_right hδ, det_unique, Matrix.sub_apply, sub_eq_zero] at this
    refine ((k G).trans this).trans (Eq.trans ?_ (k _).symm); simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P] at e1
  rw [e1, Matrix.mul_invOf_cancel_right] at e3
  rw [Matrix.mul_assoc U, ← e2]; exact e3

end ArtinSoluble.Lin
