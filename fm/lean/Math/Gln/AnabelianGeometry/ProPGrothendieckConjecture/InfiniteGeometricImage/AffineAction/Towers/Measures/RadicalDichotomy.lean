import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function Matrix
section
variable {R m : Type} [CommRing R] [IsDomain R] [Fintype m] (G : Matrix m m R)
def hasNonsingularGramFamily (n : ℕ) : Prop := ∃ X : Matrix (Fin n) m R, (X * G * Xᵀ).det ≠ 0
theorem le_card_of_hasNonsingularGramFamily {n : ℕ} (h : hasNonsingularGramFamily G n) : n ≤ Fintype.card m := by
  obtain ⟨X, hX⟩ := h
  have l := Matrix.linearIndependent_rows_of_det_ne_zero hX
  have : LinearIndependent R X.row := LinearIndependent.of_comp (Matrix.vecMulLinear (G * Xᵀ)) (by
    convert l using 1
    rw [Matrix.mul_assoc]
    rfl)
  simpa using this.fintype_card_le_finrank
theorem hasNonsingularGramFamily_add_of_orthogonal {n j : ℕ} (X : Matrix (Fin n) m R) (U : Matrix (Fin j) m R) (z : X * G * Uᵀ = 0) (hX : (X * G * Xᵀ).det ≠ 0) (hU : (U * G * Uᵀ).det ≠ 0) : hasNonsingularGramFamily G (n + j) := by
  refine ⟨(fromRows X U).submatrix finSumFinEquiv.symm id, ?_⟩
  have e : (fromRows X U).submatrix finSumFinEquiv.symm id * G * ((fromRows X U).submatrix finSumFinEquiv.symm id)ᵀ =
      (fromBlocks (X * G * Xᵀ) 0 (U * G * Xᵀ) (U * G * Uᵀ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [← z, ← fromRows_mul_fromCols, ← transpose_fromRows, ← fromRows_mul]
    rfl
  rw [e, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  exact mul_ne_zero hX hU
variable {G} {ε : R} (hG : ∀ a b, G a b = ε * G b a)
include hG
omit [IsDomain R] in
theorem mulVec_eq_smul_vecMul (v : m → R) : G *ᵥ v = ε • (v ᵥ* G) := by
  funext a
  simp only [mulVec, vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [hG a b]; ring
omit [IsDomain R] in
theorem vecMul_eq_smul_mulVec (v : m → R) : v ᵥ* G = ε • (G *ᵥ v) := by
  funext a
  simp only [mulVec, vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [hG b a]; ring
theorem exists_maximal_gram_family_span_mod_radical : ∃ (n : ℕ) (X : Matrix (Fin n) m R), (X * G * Xᵀ).det ≠ 0 ∧ ∀ ξ : m → R, ∃ c : Fin n → R, G *ᵥ ((X * G * Xᵀ).det • ξ - c ᵥ* X) = 0 := by
  classical
  have h0 : hasNonsingularGramFamily G 0 := ⟨0, by simp⟩
  obtain ⟨X, hX⟩ := Nat.findGreatest_spec (P := hasNonsingularGramFamily G) (Nat.zero_le (Fintype.card m)) h0
  have mx : ∀ j (U : Matrix (Fin (j + 1)) m R), X * G * Uᵀ = 0 → (U * G * Uᵀ).det = 0 := fun j U z => by
    by_contra hU
    have := hasNonsingularGramFamily_add_of_orthogonal G X U z hX hU
    exact Nat.findGreatest_is_greatest (by omega) (le_card_of_hasNonsingularGramFamily G this) this
  have gr : ∀ {j} (U : Matrix (Fin j) m R) a b, (U * G * Uᵀ) a b = U a ⬝ᵥ G *ᵥ U b := fun U a b => by rw [Matrix.mul_assoc]; rfl
  have og : ∀ {j} (U : Matrix (Fin j) m R), (∀ a, X *ᵥ (G *ᵥ U a) = 0) → X * G * Uᵀ = 0 := fun U h => by
    ext i a
    rw [Matrix.mul_assoc]
    exact congrFun (h a) i
  have b1 : ∀ v, X *ᵥ (G *ᵥ v) = 0 → v ⬝ᵥ G *ᵥ v = 0 := fun v hv => by
    have := mx 0 (Matrix.of fun _ => v) (og _ fun _ => hv)
    rwa [det_fin_one, gr] at this
  have b2 : ∀ v w, X *ᵥ (G *ᵥ v) = 0 → X *ᵥ (G *ᵥ w) = 0 → v ⬝ᵥ G *ᵥ w = 0 := fun v w hv hw => by
    have := mx 1 (Matrix.of ![v, w]) (og _ (by intro a; fin_cases a <;> assumption))
    rw [det_fin_two, gr, gr, gr, gr] at this
    have e : v ⬝ᵥ G *ᵥ v * (w ⬝ᵥ G *ᵥ w) - v ⬝ᵥ G *ᵥ w * (w ⬝ᵥ G *ᵥ v) = 0 := this
    rw [b1 v hv, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at e
    rcases e with e | e
    · exact e
    · rw [dotProduct_mulVec, vecMul_eq_smul_mulVec hG, smul_dotProduct, dotProduct_comm, e, smul_zero]
  have o : ∀ ξ, X *ᵥ (G *ᵥ ((X * G * Xᵀ).det • ξ - (adjugate (X * G * Xᵀ) *ᵥ (X *ᵥ (G *ᵥ ξ))) ᵥ* X)) = 0 := fun ξ => by
    have hc : ∀ c, X *ᵥ (G *ᵥ (c ᵥ* X)) = (X * G * Xᵀ) *ᵥ c := fun c => by
      rw [← mulVec_transpose]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, hc]
    generalize X *ᵥ (G *ᵥ ξ) = b
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, sub_self]
  refine ⟨_, X, hX, fun ξ => ⟨adjugate (X * G * Xᵀ) *ᵥ (X *ᵥ (G *ᵥ ξ)), funext fun a => ?_⟩⟩
  have := b2 _ _ (o (Pi.single a 1)) (o ξ)
  rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct, ← dotProduct_mulVec, o, dotProduct_zero, sub_zero, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hX
theorem radical_sum_ne_zero_or_vecMul_eq_const : ∃ (n : ℕ) (X : Matrix (Fin n) m R), (X * G * Xᵀ).det ≠ 0 ∧ (∀ ξ : m → R, ∃ c : Fin n → R, G *ᵥ ((X * G * Xᵀ).det • ξ - c ᵥ* X) = 0) ∧
    ((∃ l : m → R, G *ᵥ l = 0 ∧ ∑ a, l a ≠ 0) ∨ ∃ l : m → R, l ᵥ* G = fun _ => (X * G * Xᵀ).det) := by
  classical
  obtain ⟨n, X, hX, h⟩ := exists_maximal_gram_family_span_mod_radical hG
  refine ⟨n, X, hX, h, ?_⟩
  choose c hc using fun a => h (Pi.single a 1)
  by_cases e : ∃ a, ∑ b, ((X * G * Xᵀ).det • Pi.single a 1 - c a ᵥ* X : m → R) b ≠ 0
  · obtain ⟨a, ha⟩ := e
    exact .inl ⟨_, hc a, ha⟩
  · replace e := fun a => not_not.1 fun h => e ⟨a, h⟩
    refine .inr ⟨((X *ᵥ 1) ᵥ* adjugate (X * G * Xᵀ)) ᵥ* X, funext fun a => mul_left_cancel₀ hX ?_⟩
    have s : c a ⬝ᵥ (X *ᵥ 1) = (X * G * Xᵀ).det := by
      have := e a
      rw [← dotProduct_one, sub_dotProduct, smul_dotProduct, single_one_dotProduct, Pi.one_apply, smul_eq_mul, mul_one, ← dotProduct_mulVec, sub_eq_zero] at this
      exact this.symm
    have w : ∀ w : Fin n → R, ((w ᵥ* X) ᵥ* G) ᵥ* Xᵀ = w ᵥ* (X * G * Xᵀ) := fun w => by simp only [vecMul_vecMul]
    have t := congrArg (fun z => (((X *ᵥ 1) ᵥ* adjugate (X * G * Xᵀ)) ᵥ* X) ⬝ᵥ z) (hc a)
    simp only [dotProduct_zero] at t
    rw [dotProduct_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_single_one, ← mulVec_transpose X (c a), dotProduct_mulVec, w, vecMul_vecMul _ _ (X * G * Xᵀ), adjugate_mul, vecMul_smul, vecMul_one,
      smul_dotProduct, dotProduct_comm, s, sub_eq_zero] at t
    exact t
end
end ProPGrothendieck.SO.A.B
