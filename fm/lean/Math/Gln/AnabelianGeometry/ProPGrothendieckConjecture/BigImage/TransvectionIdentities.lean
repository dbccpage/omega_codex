import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.AlternatingFormRankOne

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K

section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m] {Ω : Matrix m m K}

theorem form_adjoint_rankOneOfForm (hΩ : Ωᵀ = -Ω) (hd : IsUnit Ω.det) (x y : m → K) : Ω⁻¹ * (rankOneOfForm Ω x y)ᵀ * Ω = -rankOneOfForm Ω y x := by
  have e : Ω⁻¹ *ᵥ (y ᵥ* Ω) = -y := by
    rw [← mulVec_transpose, hΩ, neg_mulVec, mulVec_neg, mulVec_mulVec, Ω.nonsing_inv_mul hd, one_mulVec]
  simp only [rankOneOfForm]
  rw [transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, e, neg_vecMulVec]

theorem exists_alternatingFormOfMatrix_eq_one (hd : IsUnit Ω.det) {v : m → K} (hv : v ≠ 0) : ∃ a, alternatingFormOfMatrix Ω v a = 1 := by
  have h : v ᵥ* Ω ≠ 0 := fun e => hv (by simpa [vecMul_vecMul, Ω.mul_nonsing_inv hd] using congrArg (· ᵥ* Ω⁻¹) e)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  replace hj : (v ᵥ* Ω) j ≠ 0 := hj
  exact ⟨((v ᵥ* Ω) j)⁻¹ • Pi.single j 1, by simp [alternatingFormOfMatrix, dotProduct_smul, dotProduct_single, hj]⟩

theorem eigenvector_of_commute_rank_one_square (hd : IsUnit Ω.det) {Z : Matrix m m K} {v : m → K} (c : rankOneOfForm Ω v v * Z = Z * rankOneOfForm Ω v v) :
    ∃ l : K, Z *ᵥ v = l • v := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  obtain ⟨a, ha⟩ := exists_alternatingFormOfMatrix_eq_one hd hv
  refine ⟨alternatingFormOfMatrix Ω v (Z *ᵥ a), ?_⟩
  have e := congrArg (· *ᵥ a) c
  simp only [← mulVec_mulVec, rankOneOfForm_mulVec, ha, one_smul] at e
  exact e.symm

variable [CharZero K]

theorem map_transvection_conj (hΩ : Ωᵀ = -Ω) {D : (Fin 4 → m) → K} (h : IsFixedByTransvections Ω D) (v : m → K) (θ : Matrix m m K)
    (hθ : θ = rankOneOfForm Ω v v ∨ -θ = rankOneOfForm Ω v v) (b : Matrix m m K) :
    pr D ((1 - θ) * b * (1 + θ)) = (1 - θ) * pr D b * (1 + θ) := by
  have q : θ * θ = 0 := by
    rcases hθ with rfl | e
    · exact rankOneOfForm_self_mul_self hΩ v
    · rw [← neg_mul_neg, e, rankOneOfForm_self_mul_self hΩ v]
  have z : (1 - θ) * (1 + θ) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, q, add_zero, add_sub_cancel_right]
  have e := pr_tn_mulVec_eq_mul (1 + θ) (1 - θ) (1 + θ) (1 - θ) D b
  rw [h v θ hθ] at e
  rw [e, show (1 - θ) * ((1 + θ) * pr D ((1 - θ) * b * (1 + θ)) * (1 - θ)) * (1 + θ) =
    (1 - θ) * (1 + θ) * pr D ((1 - θ) * b * (1 + θ)) * ((1 - θ) * (1 + θ)) by simp only [Matrix.mul_assoc],
    z, Matrix.one_mul, Matrix.mul_one]

theorem map_bracket_and_sandwich_rank_one_square (hΩ : Ωᵀ = -Ω) {D : (Fin 4 → m) → K} (h : IsFixedByTransvections Ω D) (v : m → K) (b : Matrix m m K) :
    pr D (rankOneOfForm Ω v v * b - b * rankOneOfForm Ω v v) = rankOneOfForm Ω v v * pr D b - pr D b * rankOneOfForm Ω v v ∧
    pr D (rankOneOfForm Ω v v * b * rankOneOfForm Ω v v) = rankOneOfForm Ω v v * pr D b * rankOneOfForm Ω v v := by
  have p := map_transvection_conj hΩ h v _ (.inl rfl) b
  have n := map_transvection_conj hΩ h v (-rankOneOfForm Ω v v) (.inr (neg_neg _)) b
  rw [sub_neg_eq_add, ← sub_eq_add_neg] at n
  have two : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · refine smul_right_injective (Matrix m m K) two ?_
    dsimp only
    rw [← map_smul, show (2:K) • (rankOneOfForm Ω v v * b - b * rankOneOfForm Ω v v) = (1 + rankOneOfForm Ω v v) * b * (1 - rankOneOfForm Ω v v) -
      (1 - rankOneOfForm Ω v v) * b * (1 + rankOneOfForm Ω v v) by rw [two_smul]; noncomm_ring, map_sub, n, p, two_smul]
    noncomm_ring
  · refine smul_right_injective (Matrix m m K) two ?_
    dsimp only
    rw [← map_smul, show (2:K) • (rankOneOfForm Ω v v * b * rankOneOfForm Ω v v) = (2:K) • b - ((1 - rankOneOfForm Ω v v) * b * (1 + rankOneOfForm Ω v v) +
      (1 + rankOneOfForm Ω v v) * b * (1 - rankOneOfForm Ω v v)) by rw [two_smul, two_smul]; noncomm_ring, map_sub, map_add, map_smul, p, n,
      two_smul, two_smul]
    noncomm_ring
end
end ProPGrothendieck.BigImage₂
