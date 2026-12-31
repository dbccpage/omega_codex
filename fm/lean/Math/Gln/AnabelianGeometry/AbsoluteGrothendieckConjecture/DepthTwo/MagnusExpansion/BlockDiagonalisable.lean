import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.SenOperatorRankOne.Arch Matrix
open scoped Kronecker

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def letterPairToWord {h : ℕ} : Fin h ⊕ (Fin h × Fin h) → nonemptyWordLe h 2
  | Sum.inl i => wordOfLetter i
  | Sum.inr x => wordOfPair x.1 x.2

def wordToLetterPair {h : ℕ} : nonemptyWordLe h 2 → Fin h ⊕ (Fin h × Fin h)
  | ⟨[i], _⟩ => Sum.inl i
  | ⟨[i, l], _⟩ => Sum.inr (i, l)
  | ⟨[], hw⟩ => False.elim (by simp at hw)
  | ⟨_ :: _ :: _ :: _, hw⟩ => False.elim (by simp at hw)

def letterPairEquivWord (h : ℕ) : Fin h ⊕ (Fin h × Fin h) ≃ nonemptyWordLe h 2 where
  toFun := letterPairToWord
  invFun := wordToLetterPair
  left_inv x := by rcases x with i | ⟨i, l⟩ <;> rfl
  right_inv w := by
    rcases w with ⟨w, hw⟩
    match w, hw with
    | [i], _ => rfl
    | [i, l], _ => rfl
    | [], hw => exact False.elim (by simp at hw)
    | _ :: _ :: _ :: _, hw => exact False.elim (by simp at hw)

theorem diagonalisable_of_annihilated_zero_one_two {I : Type} [Fintype I] [DecidableEq I] (N : Matrix I I ℂ_[p])
    (hq : N * (N - 1) * (N - 1 - 1) = 0) :
    ∃ (m : ℕ) (e : Fin m → I → ℂ_[p]) (k : Fin m → ℤ),
      (∀ l, N *ᵥ e l = (k l : ℂ_[p]) • e l) ∧
        ∀ v : I → ℂ_[p], ∃ t : Fin m → ℂ_[p], v = ∑ l, t l • e l := by
  let L : Fin 3 → Matrix I I ℂ_[p] :=
    ![(2⁻¹ : ℂ_[p]) • ((N - 1) * (N - 1 - 1)), -(N * (N - 1 - 1)), (2⁻¹ : ℂ_[p]) • (N * (N - 1))]
  let kk : Fin 3 → ℤ := ![0, 1, 2]
  have h0 : N * ((2⁻¹ : ℂ_[p]) • ((N - 1) * (N - 1 - 1))) =
      ((0 : ℤ) : ℂ_[p]) • ((2⁻¹ : ℂ_[p]) • ((N - 1) * (N - 1 - 1))) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hq]; simp
  have h1 : N * -(N * (N - 1 - 1)) = ((1 : ℤ) : ℂ_[p]) • -(N * (N - 1 - 1)) := by
    have e1 : N * -(N * (N - 1 - 1)) = -(N * (N - 1 - 1)) - N * (N - 1) * (N - 1 - 1) := by
      noncomm_ring
    rw [e1, hq]; simp
  have h2 : N * ((2⁻¹ : ℂ_[p]) • (N * (N - 1))) =
      ((2 : ℤ) : ℂ_[p]) • ((2⁻¹ : ℂ_[p]) • (N * (N - 1))) := by
    have e2 : N * (N * (N - 1)) = N * (N - 1) + N * (N - 1) + N * (N - 1) * (N - 1 - 1) := by
      noncomm_ring
    rw [Matrix.mul_smul, e2, hq, add_zero, ← two_smul ℂ_[p] (N * (N - 1)), smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have heig : ∀ k, N * L k = (kk k : ℂ_[p]) • L k := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have hsum : ∑ k, L k = 1 := by
    have e3 : (N - 1) * (N - 1 - 1) + N * (N - 1) =
        (N * (N - 1 - 1) + 1) + (N * (N - 1 - 1) + 1) := by noncomm_ring
    rw [Fin.sum_univ_three]
    show (2⁻¹ : ℂ_[p]) • ((N - 1) * (N - 1 - 1)) + -(N * (N - 1 - 1)) +
      (2⁻¹ : ℂ_[p]) • (N * (N - 1)) = 1
    rw [add_right_comm, ← smul_add, e3, ← two_smul ℂ_[p], smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
    abel
  let eJ : Fin 3 × I → I → ℂ_[p] := fun x => L x.1 *ᵥ Pi.single x.2 1
  let σ := Fintype.equivFin (Fin 3 × I)
  refine ⟨Fintype.card (Fin 3 × I), fun l => eJ (σ.symm l), fun l => kk (σ.symm l).1, ?_, ?_⟩
  · intro l
    show N *ᵥ (L (σ.symm l).1 *ᵥ Pi.single (σ.symm l).2 1) = _
    rw [Matrix.mulVec_mulVec, heig, Matrix.smul_mulVec]
  · intro v
    refine ⟨fun l => v (σ.symm l).2, ?_⟩
    show v = ∑ l, v (σ.symm l).2 • eJ (σ.symm l)
    have hc := Equiv.sum_comp σ.symm (fun x => v x.2 • eJ x)
    rw [hc, Fintype.sum_prod_type]
    calc v = (∑ k, L k) *ᵥ v := by rw [hsum, Matrix.one_mulVec]
      _ = ∑ k, L k *ᵥ v := Matrix.sum_mulVec _ _ _
      _ = ∑ k, ∑ b, v b • eJ (k, b) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        conv_lhs => rw [pi_eq_sum_univ' v]
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun b _ => Matrix.mulVec_smul _ _ _

theorem commuting_idempotents_add_cubic {m : Type} [Fintype m] [DecidableEq m] (a b : Matrix m m ℂ_[p])
    (ha : a * a = a) (hb : b * b = b) (hab : a * b = b * a) :
    (a + b) * (a + b - 1) * (a + b - 1 - 1) = 0 ∧
      (a + b - 1) * (a + b - 1 - 1) = (1 - a) * (1 - b) + (1 - a) * (1 - b) ∧
        (a + b) * (a + b - 1 - 1) = -(a * (1 - b) + (1 - a) * b) := by
  have e2 : (a + b - 1) * (a + b - 1 - 1) = (1 - a) * (1 - b) + (1 - a) * (1 - b) +
      ((a * a - a) + (b * b - b) + (b * a - a * b)) := by noncomm_ring
  have e3 : (a + b) * (a + b - 1 - 1) = -(a * (1 - b) + (1 - a) * b) +
      ((a * a - a) + (b * b - b) + (b * a - a * b)) := by noncomm_ring
  have e1 : (a + b) * ((1 - a) * (1 - b)) =
      (a - a * a) * (1 - b) + (1 - a) * (b - b * b) + (a * b - b * a) * (1 - b) := by
    noncomm_ring
  simp only [ha, hb, hab, sub_self, add_zero, Matrix.zero_mul, Matrix.mul_zero]
    at e1 e2 e3
  refine ⟨?_, e2, e3⟩
  rw [Matrix.mul_assoc, e2, Matrix.mul_add, e1, add_zero]

theorem fromBlocks_mul_sub_one_mul_sub_two_eq_zero {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (P : Matrix n n ℂ_[p]) (B : Matrix m n ℂ_[p]) (Q : Matrix m m ℂ_[p]) (hP : P * P = P)
    (hQ : Q * (Q - 1) * (Q - 1 - 1) = 0) (h0 : (Q - 1) * (Q - 1 - 1) * B * (1 - P) = 0)
    (h1 : Q * (Q - 1 - 1) * B * P = 0) :
    fromBlocks P 0 B Q * (fromBlocks P 0 B Q - 1) * (fromBlocks P 0 B Q - 1 - 1) = 0 := by
  have hs : ∀ (A : Matrix n n ℂ_[p]) (C : Matrix m n ℂ_[p]) (D : Matrix m m ℂ_[p]),
      fromBlocks A 0 C D - 1 = fromBlocks (A - 1) 0 C (D - 1) := by
    intro A C D
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hs, hs, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [← fromBlocks_zero]
  congr 1
  · rw [Matrix.mul_sub P P 1, hP, Matrix.mul_one, sub_self, Matrix.zero_mul]
  · have h01 := congrArg₂ (· + ·) h0 h1
    simp only [add_zero] at h01
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc] at h01 ⊢
    simp only [hP]
    rw [← h01]
    abel

theorem kronecker_mul_mul_apply {n : Type} [Fintype n] (X Y : Matrix n n ℂ_[p]) (B : Matrix (n × n) n ℂ_[p])
    (Z : Matrix n n ℂ_[p]) (i l j' : n) :
    ((X ⊗ₖ Y) * B * Z) (i, l) j' = ∑ a, ∑ b, ∑ c, X i a * Y l b * B (a, b) c * Z c j' := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem mul_degreeRaisingContraction_mul_apply {h : ℕ} (X Z : Matrix (Fin h) (Fin h) ℂ_[p])
    (Θ : nonemptyWordLe h 2 → nonemptyWordLe h 2 → ℂ_[p]) (y : Fin h → ℂ_[p]) (i j' : Fin h) :
    (X * degreeRaisingContraction p Θ y * Z) i j' =
      ∑ a, ∑ b, ∑ c, X i a * y b * Θ (wordOfPair b a) (wordOfLetter c) * Z c j' := by
  simp only [Matrix.mul_apply, degreeRaisingContraction, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem symmetrisation_correction_eq_zero {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ_[p]) (hP : P * P = P)
    (y : n → ℂ_[p]) (hy : Matrix.vecMul y P = 0) (i j' : n) :
    ∑ a, ∑ b, ∑ c, P i a * y b * ((if c = b then P a c else 0) + (if c = a then P b c else 0) -
      (if a = b then P a c else 0)) * P c j' = 0 := by
  simp only [mul_add, mul_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ a, ∑ b, ∑ c, P i a * y b * (if c = b then P a c else 0) * P c j' =
      ∑ b, P i b * y b * P b j' := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ a, ∑ c, P i a * y b * (if c = b then P a c else 0) * P c j'
        = ∑ a, P i a * P a b * (y b * P b j') := Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp), if_pos rfl]
          ring
      _ = (∑ a, P i a * P a b) * (y b * P b j') := (Finset.sum_mul _ _ _).symm
      _ = P i b * y b * P b j' := by rw [← Matrix.mul_apply, hP]; ring
  have t2 : ∑ a, ∑ b, ∑ c, P i a * y b * (if c = a then P b c else 0) * P c j' = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hya : ∑ b, y b * P b a = 0 := congrFun hy a
    calc ∑ b, ∑ c, P i a * y b * (if c = a then P b c else 0) * P c j'
        = ∑ b, P i a * P a j' * (y b * P b a) := Finset.sum_congr rfl fun b _ => by
          rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp), if_pos rfl]
          ring
      _ = 0 := by rw [← Finset.mul_sum, hya, mul_zero]
  have t3 : ∑ a, ∑ b, ∑ c, P i a * y b * (if a = b then P a c else 0) * P c j' =
      ∑ a, P i a * y a * P a j' := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    have hPa : P a j' = ∑ c, P a c * P c j' := by rw [← Matrix.mul_apply, hP]
    rw [hPa, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · ring
    · exact absurd (by trivial) hc
  rw [t1, t2, t3, add_zero, sub_self]

theorem wordBlockMatrix_diagonalisable : WordBlockMatrixDiagonalisable p := by
  intro h Θ hG2a hG2b hD hG4 hG5 hG6
  set P := lengthOneBlock p Θ with hPdef
  set B : Matrix (Fin h × Fin h) (Fin h) ℂ_[p] :=
    Matrix.of fun x j => Θ (wordOfPair x.1 x.2) (wordOfLetter j) with hBdef
  have hPP : P * P = P := by
    obtain ⟨m, ev, k, hk01, hev, hspan⟩ := hD
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    obtain ⟨t, rfl⟩ := hspan v
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hev, smul_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hk01 l with hl | hl <;> simp [hl]
  have hyrow : ∀ i, Matrix.vecMul ((1 - P) i) P = 0 := fun i => by
    funext j
    show ((1 - P) * P) i j = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    rfl
  have hucol : ∀ j', P.mulVec (fun c => (1 - P) c j') = 0 := fun j' => by
    funext i
    show (P * (1 - P)) i j' = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    rfl
  have hB : ∀ a b c, B (a, b) c = Θ (wordOfPair a b) (wordOfLetter c) := fun _ _ _ => rfl
  have F1 : ((1 - P) ⊗ₖ (1 - P)) * B * (1 - P) = 0 := by
    ext ⟨i, l⟩ j'
    rw [Matrix.zero_apply, kronecker_mul_mul_apply]
    exact hG6 ((1 - P) i) ((1 - P) l) (fun c => (1 - P) c j') (hyrow i) (hyrow l) (hucol j')
  have F2 : (P ⊗ₖ (1 - P)) * B * P = 0 := by
    ext ⟨i, l⟩ j'
    rw [Matrix.zero_apply, kronecker_mul_mul_apply]
    have hsw : ∀ a b c, P i a * (1 - P) l b * B (a, b) c * P c j' =
        -(P i a * (1 - P) l b * Θ (wordOfPair b a) (wordOfLetter c) * P c j') +
          P i a * (1 - P) l b * ((if c = b then P a c else 0) + (if c = a then P b c else 0) -
            (if a = b then P a c else 0)) * P c j' := by
      intro a b c
      rw [hB, ← hG5 a b c]
      ring
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => hsw a b c).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← mul_degreeRaisingContraction_mul_apply p P P Θ ((1 - P) l) i j', hG4 _ (hyrow l), Matrix.zero_apply, neg_zero,
      zero_add]
    exact symmetrisation_correction_eq_zero p P hPP ((1 - P) l) (hyrow l) i j'
  have F3 : ((1 - P) ⊗ₖ P) * B * P = 0 := by
    ext ⟨i, l⟩ j'
    rw [Matrix.zero_apply, kronecker_mul_mul_apply, Finset.sum_comm]
    have h' : ∑ b, ∑ a, ∑ c, P l b * (1 - P) i a * Θ (wordOfPair a b) (wordOfLetter c) * P c j' = 0 := by
      rw [← mul_degreeRaisingContraction_mul_apply p P P Θ ((1 - P) i) l j', hG4 _ (hyrow i)]
      rfl
    refine Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => ?_) h'
    rw [hB]
    ring
  have ha : (P ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℂ_[p])) * (P ⊗ₖ 1) = P ⊗ₖ 1 := by
    rw [← mul_kronecker_mul, hPP, Matrix.mul_one]
  have hb : ((1 : Matrix (Fin h) (Fin h) ℂ_[p]) ⊗ₖ P) * (1 ⊗ₖ P) = 1 ⊗ₖ P := by
    rw [← mul_kronecker_mul, hPP, Matrix.mul_one]
  have hab : (P ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℂ_[p])) * (1 ⊗ₖ P) = (1 ⊗ₖ P) * (P ⊗ₖ 1) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have s1 : 1 - P ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℂ_[p]) = (1 - P) ⊗ₖ 1 := by
    rw [← one_kronecker_one]
    ext ⟨i, l⟩ ⟨j, m⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
    ring
  have s2 : 1 - (1 : Matrix (Fin h) (Fin h) ℂ_[p]) ⊗ₖ P = 1 ⊗ₖ (1 - P) := by
    rw [← one_kronecker_one]
    ext ⟨i, l⟩ ⟨j, m⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
    ring
  have k1 : (1 - P ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℂ_[p])) * (1 - 1 ⊗ₖ P) = (1 - P) ⊗ₖ (1 - P) := by
    rw [s1, s2, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have k2 : P ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℂ_[p]) * (1 - 1 ⊗ₖ P) = P ⊗ₖ (1 - P) := by
    rw [s2, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have k3 : (1 - P ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℂ_[p])) * (1 ⊗ₖ P) = (1 - P) ⊗ₖ P := by
    rw [s1, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨hQ, hQ0, hQ1⟩ := commuting_idempotents_add_cubic p _ _ ha hb hab
  have h0 : (P ⊗ₖ 1 + 1 ⊗ₖ P - 1) * (P ⊗ₖ 1 + 1 ⊗ₖ P - 1 - 1) * B * (1 - P) = 0 := by
    rw [hQ0, Matrix.add_mul, Matrix.add_mul, k1, F1, add_zero]
  have h1 : (P ⊗ₖ 1 + 1 ⊗ₖ P) * (P ⊗ₖ 1 + 1 ⊗ₖ P - 1 - 1) * B * P = 0 := by
    rw [hQ1, Matrix.neg_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.add_mul, k2, k3, F2, F3,
      add_zero, neg_zero]
  have hqM := fromBlocks_mul_sub_one_mul_sub_two_eq_zero p P B _ hPP hQ h0 h1
  set e := letterPairEquivWord h
  have hMe : ∀ x y, fromBlocks P 0 B (P ⊗ₖ 1 + 1 ⊗ₖ P) x y = Θ (e x) (e y) := by
    rintro (i | ⟨i, l⟩) (j | ⟨j, m⟩)
    · rfl
    · exact (hG2a i j m).symm
    · rfl
    · show (P ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℂ_[p]) + (1 : Matrix (Fin h) (Fin h) ℂ_[p]) ⊗ₖ P)
        (i, l) (j, m) = Θ (wordOfPair i l) (wordOfPair j m)
      rw [hG2b, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.one_apply]
  have hN : Matrix.of Θ = Matrix.reindexAlgEquiv ℂ_[p] ℂ_[p] e
      (fromBlocks P 0 B (P ⊗ₖ 1 + 1 ⊗ₖ P)) := by
    ext i j
    simp [Matrix.reindex_apply, hMe]
  have hqN : Matrix.of Θ * (Matrix.of Θ - 1) * (Matrix.of Θ - 1 - 1) = 0 := by
    rw [hN, ← map_one (Matrix.reindexAlgEquiv ℂ_[p] ℂ_[p] e), ← map_sub, ← map_sub, ← map_mul,
      ← map_mul, hqM, map_zero]
  obtain ⟨m, ev, k, hev, hspan⟩ := diagonalisable_of_annihilated_zero_one_two p (Matrix.of Θ) hqN
  refine ⟨m, ev, k, fun l => ?_, hspan⟩
  rw [← hev l]
  funext w
  simp only [infiniteMatrixMulVec]
  rw [tsum_fintype]
  rfl

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
