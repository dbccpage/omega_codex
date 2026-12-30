import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.ComplexStructure

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

variable {T T' T'' : Mat ℂ (g + g)} {s s' : Mat ℝ (g + g)} {Ω : Mat ℂ g}
theorem Sim.refl (T : Mat ℂ (g + g)) : Sim T T := ⟨1, isUnit_one, by rw [Matrix.one_mul]⟩
theorem Sim.symm (h : Sim T T') : Sim T' T := by
  obtain ⟨A, hA, e⟩ := h
  refine ⟨A⁻¹, isUnit_nonsing_inv_iff.mpr hA, ?_⟩
  rw [e, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]
theorem Sim.trans (h : Sim T T') (h' : Sim T' T'') : Sim T T'' := by
  obtain ⟨A, hA, e⟩ := h
  obtain ⟨A', hA', e'⟩ := h'
  exact ⟨A * A', hA.mul hA', by rw [e, e', Matrix.mul_assoc]⟩
theorem Sim.mul_right (h : Sim T T') (R) : Sim (T * R) (T' * R) := by
  obtain ⟨A, hA, e⟩ := h
  refine ⟨A, hA, ?_⟩
  rw [← Matrix.mul_assoc, e]
  simp only [Matrix.mul_assoc]
theorem Sim.per_eq (h : Sim T T') : per T = per T' := by
  obtain ⟨A, hA, e⟩ := h
  unfold per
  rw [e, submatrix_id_mul_complex A _ (Fin.natAdd g), submatrix_id_mul_complex A _ (Fin.castAdd g), Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc A⁻¹, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]
theorem basePeriodMatrix_mul_symplecticMatrix : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * StandardAlternatingMatrix₂ ℂ g = I • NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) :=
  basePeriodMatrix_mul_symplecticMatrix_eq_I_smul
theorem InU.mul (h : InU T) (hs : IsSymplecticMatrix s) : InU (T * cx s) := by
  obtain ⟨s0, hs0, hsim⟩ := h
  exact ⟨s0 * s, hs0.mul hs, by rw [complexify_mul_eq]; exact hsim.mul_right (cx s)⟩
theorem InU.sieg (h : InU T) : Sieg (per T) := by
  obtain ⟨s, hs, hsim⟩ := h
  rw [hsim.per_eq]
  exact (isUnit_submatrix_and_siegel_period_of_isSp hs).2
theorem InU.factor (h : InU T) :
    ∃ A : Mat ℂ g, IsUnit A ∧ NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T = A * NormalizedPeriodMatrix (per T) := by
  obtain ⟨s, hs, hsim⟩ := h
  have hp := hsim.per_eq
  obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hs
  obtain ⟨A, hA, e'⟩ := hsim
  refine ⟨A * B, hA.mul hB, ?_⟩
  rw [e', e, hp, Matrix.mul_assoc]
theorem sim_of_per_eq (h : InU T) (h' : InU T') (e : per T = per T') : Sim T T' := by
  obtain ⟨A, hA, eA⟩ := h.factor
  obtain ⟨A', hA', eA'⟩ := h'.factor
  refine ⟨A * A'⁻¹, hA.mul (isUnit_nonsing_inv_iff.mpr hA'), ?_⟩
  rw [eA, eA', e, Matrix.mul_assoc, ← Matrix.mul_assoc A'⁻¹,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA'), Matrix.one_mul]
theorem InU.differentiableAt_per (h : InU T) (i j) : DifferentiableAt ℂ
    (fun M : Fin (g + g) → Fin (g + g) → ℂ => per (of M) i j) (of.symm T) := by
  obtain ⟨A, hA, e⟩ := h.factor
  have hlin : ∀ (f : Fin g → Fin (g + g)) a b, DifferentiableAt ℂ
      (fun M : Fin (g + g) → Fin (g + g) → ℂ =>
        ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id f) a b) (of.symm T) := by
    intro f a b
    simp only [submatrix_apply, id, mul_apply, of_apply]
    fun_prop
  have hdet : ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of (of.symm T)).submatrix id (Fin.natAdd g)).det ≠ 0 := by
    rw [Equiv.apply_symm_apply, e, submatrix_mul_periodMatrix_natAdd]
    exact ((isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hinv := differentiableAt_matrix_inv_apply
    (fun M : Fin (g + g) → Fin (g + g) → ℂ => (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id
      (Fin.natAdd g)) (of.symm T) (hlin _) hdet
  simp only [per, mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hinv i k).mul (hlin _ k j)
theorem Hol.mul_right {Φ} (h : Hol Φ) (hs : IsSymplecticMatrix s) : Hol fun T => Φ (T * cx s) := by
  refine ⟨fun T hT => ?_, fun T T' hT' hsim => h.2 _ _ (hT'.mul hs) (hsim.mul_right _)⟩
  have hin : DifferentiableAt ℂ
      (fun M : Fin (g + g) → Fin (g + g) → ℂ => of.symm (of M * cx s)) (of.symm T) := by
    rw [differentiableAt_pi]; intro a
    rw [differentiableAt_pi]; intro b
    have := differentiableAt_mul_mul_entry (1 : Mat ℂ (g + g)) (cx s) (of.symm T) a b
    simpa only [Matrix.one_mul, of_symm_apply] using this
  have hg : DifferentiableAt ℂ (fun M : Fin (g + g) → Fin (g + g) → ℂ => Φ (of M))
      (of.symm (of (of.symm T) * cx s)) := by
    rw [Equiv.apply_symm_apply]; exact h.1 _ (hT.mul hs)
  have := hg.comp (of.symm T) hin
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using this
theorem per_one : per (1 : Mat ℂ (g + g)) = I • 1 := by
  have h1 : (NormalizedPeriodMatrix (I • (1 : Mat ℂ g))).submatrix id (Fin.natAdd g) = 1 := by
    ext a b; exact periodMatrix_natAdd _ a b
  have h2 : (NormalizedPeriodMatrix (I • (1 : Mat ℂ g))).submatrix id (Fin.castAdd g) = I • 1 := by
    ext a b; exact periodMatrix_castAdd _ a b
  unfold per
  rw [Matrix.mul_one, h1, h2, inv_one, Matrix.one_mul]
theorem periodMatrix_mul_complexStructure (hs : IsSymplecticMatrix s) : NormalizedPeriodMatrix (per (cx s)) * cx (FrameComplexStructure₅ s) = I • NormalizedPeriodMatrix (per (cx s)) := by
  obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hs
  have hdet := (isUnit_iff_isUnit_det B).mp hB
  have hsu : IsUnit s.det := (isUnit_iff_isUnit_det s).mp hs.isUnit
  have key : B * (NormalizedPeriodMatrix (per (cx s)) * cx (FrameComplexStructure₅ s)) = B * (I • NormalizedPeriodMatrix (per (cx s))) := by
    rw [← Matrix.mul_assoc, ← e, Matrix.mul_smul, ← e, Matrix.mul_assoc, ← complexify_mul_eq, FrameComplexStructure₅,
      ← Matrix.mul_assoc s, ← Matrix.mul_assoc s, mul_nonsing_inv _ hsu, Matrix.one_mul,
      complexify_mul_eq, complexify_symplecticMatrix_eq, ← Matrix.mul_assoc, basePeriodMatrix_mul_symplecticMatrix_eq_I_smul, Matrix.smul_mul]
  have := congrArg (fun M : Matrix (Fin g) (Fin (g + g)) ℂ => B⁻¹ * M) key
  simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] using this
theorem sim_complexify_iff_complexStructure_eq (hs : IsSymplecticMatrix s) (hs' : IsSymplecticMatrix s') : Sim (cx s) (cx s') ↔ FrameComplexStructure₅ s = FrameComplexStructure₅ s' := by
  have hsu : IsUnit s.det := (isUnit_iff_isUnit_det s).mp hs.isUnit
  have hsu' : IsUnit s'.det := (isUnit_iff_isUnit_det s').mp hs'.isUnit
  constructor
  · intro h
    have hp := h.per_eq
    obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hs
    have h0 : NormalizedPeriodMatrix (per (cx s)) * cx (FrameComplexStructure₅ s - FrameComplexStructure₅ s') = 0 := by
      rw [complexify_sub_eq, Matrix.mul_sub, periodMatrix_mul_complexStructure hs, hp, periodMatrix_mul_complexStructure hs', sub_self]
    have h1 : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (s * (FrameComplexStructure₅ s - FrameComplexStructure₅ s')) = 0 := by
      rw [complexify_mul_eq, ← Matrix.mul_assoc, e, Matrix.mul_assoc, h0, Matrix.mul_zero]
    have h2 := eq_zero_of_basePeriodMatrix_mul_eq_zero _ h1
    have h3 : FrameComplexStructure₅ s - FrameComplexStructure₅ s' = 0 := by
      have := congrArg (fun M => s⁻¹ * M) h2
      simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hsu, Matrix.one_mul, Matrix.mul_zero]
        using this
    exact sub_eq_zero.mp h3
  · intro h
    obtain ⟨A, eA⟩ := exists_basePeriodMatrix_mul_eq_of_commute _ (symplecticMatrix_commute_of_complexStructure_eq hsu hsu' h)
    obtain ⟨A', eA'⟩ := exists_basePeriodMatrix_mul_eq_of_commute _ (symplecticMatrix_commute_of_complexStructure_eq hsu' hsu h.symm)
    have hM : s * s'⁻¹ * (s' * s⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc s'⁻¹, nonsing_inv_mul _ hsu', Matrix.one_mul,
        mul_nonsing_inv _ hsu]
    have hAA : A * A' = 1 := by
      have e1 : (1 : Mat ℂ g) * NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) = A * A' * NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) := by
        calc (1 : Mat ℂ g) * NormalizedPeriodMatrix (I • (1 : Mat ℂ g))
            = NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (s * s'⁻¹ * (s' * s⁻¹)) := by
              rw [Matrix.one_mul, hM, complexify_one_eq, Matrix.mul_one]
          _ = A * A' * NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) := by
              rw [complexify_mul_eq, ← Matrix.mul_assoc, eA, Matrix.mul_assoc, eA', Matrix.mul_assoc]
      have := congrArg (fun X => X.submatrix id (Fin.natAdd g)) e1
      simpa only [submatrix_mul_periodMatrix_natAdd] using this.symm
    have hAu : IsUnit A := ⟨⟨A, A', hAA, mul_eq_one_comm.mp hAA⟩, rfl⟩
    refine ⟨A, hAu, ?_⟩
    calc NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s = NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (s * s'⁻¹ * s') := by
          rw [Matrix.mul_assoc, nonsing_inv_mul _ hsu', Matrix.mul_one]
      _ = A * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s') := by
          rw [complexify_mul_eq, ← Matrix.mul_assoc, eA, Matrix.mul_assoc]
theorem sim_complexify_iff_transpose_mul_eq (hs : IsSymplecticMatrix s) (hs' : IsSymplecticMatrix s') : Sim (cx s) (cx s') ↔ sᵀ * s = s'ᵀ * s' := by
  rw [sim_complexify_iff_complexStructure_eq hs hs', complexStructure_eq_mul_transpose_mul hs, complexStructure_eq_mul_transpose_mul hs']
  constructor
  · intro h
    have := congrArg (fun X => -(StandardAlternatingMatrix₂ ℝ g) * X) h
    simpa only [← Matrix.mul_assoc, Matrix.neg_mul, symplecticForm_mul_self, neg_neg, Matrix.one_mul] using this
  · intro h
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
theorem Sieg.mulVec_bijective (h : Sieg Ω) :
    Function.Bijective fun x : Fin (g + g) → ℝ => NormalizedPeriodMatrix Ω *ᵥ rc x := by
  have hY : IsUnit (Ω.map im) := h.2.isUnit
  have hYd : IsUnit (Ω.map im).det := (isUnit_iff_isUnit_det _).mp hY
  have happ : ∀ (x : Fin (g + g) → ℝ) (i : Fin g), (NormalizedPeriodMatrix Ω *ᵥ rc x) i =
      ∑ k, Ω i k * (x (Fin.castAdd g k) : ℂ) + x (Fin.natAdd g i) := by
    intro x i
    rw [mulVec, dotProduct, Fin.sum_univ_add]
    simp [rc, one_apply]
  have hre : ∀ x i, ((NormalizedPeriodMatrix Ω *ᵥ rc x) i).re = (Ω.map re *ᵥ fs x) i + sn x i := by
    intro x i; rw [happ]; simp [mulVec, dotProduct, fs, sn, Complex.re_sum]
  have him : ∀ x i, ((NormalizedPeriodMatrix Ω *ᵥ rc x) i).im = (Ω.map im *ᵥ fs x) i := by
    intro x i; rw [happ]; simp [mulVec, dotProduct, fs, Complex.im_sum]
  constructor
  · intro x y hxy
    simp only at hxy
    have h1 : Ω.map im *ᵥ fs x = Ω.map im *ᵥ fs y := by
      funext i; rw [← him, ← him, hxy]
    have h1' : fs x = fs y := (mulVec_injective_iff_isUnit.mpr hY) h1
    have h2 : sn x = sn y := by
      funext i
      have := congrArg (fun v => (v i).re) hxy
      simp only [hre, h1'] at this
      linarith
    funext a
    induction a using Fin.addCases with
    | left k => exact congrFun h1' k
    | right k => exact congrFun h2 k
  · intro z
    set x1 := (Ω.map im)⁻¹ *ᵥ (fun i => (z i).im) with hx1
    set x2 := (fun i => (z i).re) - Ω.map re *ᵥ x1 with hx2
    refine ⟨Fin.append x1 x2, ?_⟩
    have hf : fs (Fin.append x1 x2) = x1 := by funext i; simp [fs]
    have hn : sn (Fin.append x1 x2) = x2 := by funext i; simp [sn]
    funext i
    apply Complex.ext
    · rw [hre, hf, hn, hx2]; simp
    · rw [him, hf, hx1, mulVec_mulVec, mul_nonsing_inv _ hYd, one_mulVec]

end MumfordTateTateForms
