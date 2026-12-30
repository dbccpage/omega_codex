import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.StandardForm

open Complex Matrix
open scoped ComplexOrder

namespace MumfordTateTateForms

variable {g n : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

theorem riemann_relations_of_isSp {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) :
    NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s * StandardAlternatingMatrix₂ ℂ g * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s)ᵀ = 0 ∧
    NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s * StandardAlternatingMatrix₂ ℂ g * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s)ᴴ =
      (2 * I) • (1 : Mat ℂ g) := by
  have hsT : s * StandardAlternatingMatrix₂ ℝ g * sᵀ = StandardAlternatingMatrix₂ ℝ g := by
    have := hs.transpose; unfold IsSymplecticMatrix at this; rwa [transpose_transpose] at this
  have hE : cx s * StandardAlternatingMatrix₂ ℂ g * cx sᵀ = StandardAlternatingMatrix₂ ℂ g := by
    rw [← complexify_symplecticMatrix_eq, ← complexify_mul_eq, ← complexify_mul_eq, hsT]
  constructor
  · rw [transpose_mul, complexify_transpose]
    calc _ = NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (cx s * StandardAlternatingMatrix₂ ℂ g * cx sᵀ) * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)))ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [hE, basePeriodMatrix_mul_symplecticMatrix_eq_I_smul, Matrix.smul_mul, basePeriodMatrix_mul_transpose, smul_zero]
  · rw [conjTranspose_mul, complexify_conjTranspose]
    calc _ = NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * (cx s * StandardAlternatingMatrix₂ ℂ g * cx sᵀ) * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)))ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [hE, basePeriodMatrix_mul_symplecticMatrix_eq_I_smul, Matrix.smul_mul, basePeriodMatrix_mul_conjTranspose, smul_smul,
              mul_comm]

theorem isUnit_and_siegel_of_riemann_relations (A B : Mat ℂ g) (h1 : -(B * Aᵀ) + A * Bᵀ = 0)
    (h2 : -(B * Aᴴ) + A * Bᴴ = (2 * I) • (1 : Mat ℂ g)) : IsUnit B ∧ Sieg (B⁻¹ * A) := by
  have hB : IsUnit B := by
    rw [← vecMul_injective_iff_isUnit]
    intro v w hvw
    simp only at hvw
    have hv : (v - w) ᵥ* B = 0 := by rw [sub_vecMul, hvw, sub_self]
    have e1 : Bᴴ *ᵥ star (v - w) = 0 := by rw [← star_vecMul, hv, star_zero]
    have e2 : (v - w) ⬝ᵥ (((2 * I) • (1 : Mat ℂ g)) *ᵥ star (v - w)) = 0 := by
      rw [← h2, add_mulVec, ← mulVec_mulVec, e1, mulVec_zero, add_zero, neg_mulVec,
        ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, hv, zero_dotProduct, neg_zero]
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at e2
    rcases e2 with e2 | e2
    · simp at e2
    · rw [dotProduct_comm, dotProduct_star_self_eq_zero, sub_eq_zero] at e2
      exact e2
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hdetT : IsUnit Bᵀ.det := by rw [det_transpose]; exact hdet
  have hdetH : IsUnit Bᴴ.det := by
    rw [det_conjTranspose, isUnit_iff_ne_zero, star_ne_zero]; exact hdet.ne_zero
  have hBA : B * Aᵀ = A * Bᵀ := neg_add_eq_zero.mp h1
  have hsym : (B⁻¹ * A)ᵀ = B⁻¹ * A := by
    calc (B⁻¹ * A)ᵀ = Aᵀ * Bᵀ⁻¹ := by rw [transpose_mul, transpose_nonsing_inv]
      _ = B⁻¹ * (B * Aᵀ) * Bᵀ⁻¹ := by rw [← mul_assoc, nonsing_inv_mul _ hdet, one_mul]
      _ = B⁻¹ * (A * Bᵀ) * Bᵀ⁻¹ := by rw [hBA]
      _ = B⁻¹ * A := by rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hdetT, mul_one]
  refine ⟨hB, hsym, ?_⟩
  set Ω := B⁻¹ * A with hΩdef
  have hΩ : ∀ i j, Ω j i = Ω i j := fun i j => by
    have := congrFun (congrFun hsym i) j
    simpa using this
  have hdiff : Ω - Ωᴴ = (2 * I) • cx (Ω.map im) := by
    ext i j
    rw [Matrix.sub_apply, conjTranspose_apply, hΩ i j]
    apply Complex.ext <;> simp [cx] <;> ring
  have hB2 : B * (Ω - Ωᴴ) * Bᴴ = (2 * I) • (1 : Mat ℂ g) := by
    have hinvH : B⁻¹ᴴ * Bᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]
    rw [hΩdef, conjTranspose_mul, mul_sub, sub_mul, ← mul_assoc B B⁻¹ A, mul_nonsing_inv _ hdet,
      one_mul, mul_assoc B, mul_assoc Aᴴ, hinvH, mul_one, ← h2]
    abel
  rw [hdiff, Matrix.mul_smul, Matrix.smul_mul] at hB2
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  have e' : B * cx (Ω.map im) * Bᴴ = 1 := by
    have := congrArg (fun M => (2 * I)⁻¹ • M) hB2
    simpa only [smul_smul, inv_mul_cancel₀ h2I, one_smul] using this
  have hY : cx (Ω.map im) = B⁻¹ * Bᴴ⁻¹ := by
    calc cx (Ω.map im) = (B⁻¹ * B) * cx (Ω.map im) * (Bᴴ * Bᴴ⁻¹) := by
          rw [nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdetH, one_mul, mul_one]
      _ = B⁻¹ * (B * cx (Ω.map im) * Bᴴ) * Bᴴ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * Bᴴ⁻¹ := by rw [e', mul_one]
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [conjTranspose_apply, map_apply, star_trivial]
    rw [hΩ i j]
  · intro x hx
    have hrc : star (rc x) = rc x := by funext i; simp [rc]
    set w := Bᴴ⁻¹ *ᵥ rc x with hw
    have hw0 : w ≠ 0 := by
      intro h0
      apply hx
      have : rc x = Bᴴ *ᵥ w := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hdetH, one_mulVec]
      rw [h0, mulVec_zero] at this
      funext i
      have := congrFun this i
      simpa [rc] using this
    have hstar : star w = rc x ᵥ* B⁻¹ := by
      rw [hw, star_mulVec, hrc, conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
    have key : ((star x ⬝ᵥ (Ω.map im *ᵥ x) : ℝ) : ℂ) = ∑ i, ((normSq (w i) : ℝ) : ℂ) := by
      have e1 : ((star x ⬝ᵥ (Ω.map im *ᵥ x) : ℝ) : ℂ) = rc x ⬝ᵥ (cx (Ω.map im) *ᵥ rc x) := by
        simp [dotProduct, mulVec, rc, cx]
      rw [e1, hY, ← mulVec_mulVec, dotProduct_mulVec, ← hw, ← hstar]
      simp only [dotProduct, Pi.star_apply, Complex.normSq_eq_conj_mul_self]
      rfl
    have hpos : 0 < ∑ i, normSq (w i) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
      exact Finset.sum_pos' (fun j _ => normSq_nonneg _) ⟨i, Finset.mem_univ _, normSq_pos.mpr hi⟩
    have : star x ⬝ᵥ (Ω.map im *ᵥ x) = ∑ i, normSq (w i) := by exact_mod_cast key
    rw [this]; exact hpos

theorem isUnit_submatrix_and_siegel_period_of_isSp {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) :
    IsUnit ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s).submatrix id (Fin.natAdd g)) ∧ Sieg (per (cx s)) := by
  obtain ⟨r1, r2⟩ := riemann_relations_of_isSp hs
  rw [mul_symplecticMatrix_mul_transpose] at r1
  rw [mul_symplecticMatrix_mul_conjTranspose] at r2
  exact isUnit_and_siegel_of_riemann_relations _ _ r1 r2

theorem eq_submatrix_mul_periodMatrix (P : Matrix (Fin g) (Fin (g + g)) ℂ)
    (hB : IsUnit (P.submatrix id (Fin.natAdd g))) :
    P = P.submatrix id (Fin.natAdd g) *
      NormalizedPeriodMatrix ((P.submatrix id (Fin.natAdd g))⁻¹ * P.submatrix id (Fin.castAdd g)) := by
  ext i j
  induction j using Fin.addCases with
  | left k =>
    rw [mul_periodMatrix_castAdd, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB), one_mul]
    rfl
  | right k =>
    rw [mul_periodMatrix_natAdd]
    rfl

theorem basePeriodMatrix_mul_complexify_apply (N : Mat ℝ (g + g)) (i : Fin g) (j : Fin (g + g)) :
    (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx N) i j = I * N (Fin.castAdd g i) j + N (Fin.natAdd g i) j := by
  rw [mul_apply, Fin.sum_univ_add]
  simp [cx, one_apply]

theorem eq_zero_of_basePeriodMatrix_mul_eq_zero (N : Mat ℝ (g + g)) (h : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx N = 0) : N = 0 := by
  ext a j
  induction a using Fin.addCases with
  | left i =>
    have e := basePeriodMatrix_mul_complexify_apply N i j
    rw [h] at e
    have := congrArg Complex.im e
    simp at this
    simpa using this.symm
  | right i =>
    have e := basePeriodMatrix_mul_complexify_apply N i j
    rw [h] at e
    have := congrArg Complex.re e
    simp at this
    simpa using this.symm

theorem basePeriodMatrix_mul_of_commute_symplecticMatrix (M : Mat ℝ (g + g)) (h : StandardAlternatingMatrix₂ ℝ g * M = M * StandardAlternatingMatrix₂ ℝ g) :
    NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx M = (of fun i k : Fin g =>
      (M (Fin.castAdd g i) (Fin.castAdd g k) : ℂ) + I * M (Fin.castAdd g i) (Fin.natAdd g k)) *
      NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) := by
  have h1 : ∀ i k, M (Fin.natAdd g i) (Fin.castAdd g k) = -M (Fin.castAdd g i) (Fin.natAdd g k) :=
    fun i k => by
      have := congrFun (congrFun h (Fin.castAdd g i)) (Fin.castAdd g k)
      rwa [symplecticMatrix_mul_castAdd, mul_symplecticMatrix_castAdd] at this
  have h2 : ∀ i k, M (Fin.natAdd g i) (Fin.natAdd g k) = M (Fin.castAdd g i) (Fin.castAdd g k) :=
    fun i k => by
      have := congrFun (congrFun h (Fin.castAdd g i)) (Fin.natAdd g k)
      rwa [symplecticMatrix_mul_castAdd, mul_symplecticMatrix_natAdd] at this
  ext i j
  induction j using Fin.addCases with
  | left k =>
    rw [basePeriodMatrix_mul_complexify_apply, mul_periodMatrix_castAdd, h1]
    simp [mul_apply, one_apply]
    apply Complex.ext <;> simp <;> ring
  | right k =>
    rw [basePeriodMatrix_mul_complexify_apply, mul_periodMatrix_natAdd, h2]
    simp
    ring

end MumfordTateTateForms
