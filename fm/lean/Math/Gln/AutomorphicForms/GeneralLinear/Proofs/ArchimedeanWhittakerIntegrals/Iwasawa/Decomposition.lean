import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ComplexOrder

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanIwasawaDecomposition₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem inj (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.det ≠ 0) : Function.Injective A.mulVec := by
  intro v w h
  have h1 : A⁻¹ * A = 1 := nonsing_inv_mul A hA.isUnit
  calc v = (A⁻¹ * A) *ᵥ v := by rw [h1, one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = A⁻¹ *ᵥ (A *ᵥ w) := by rw [h]
    _ = w := by rw [mulVec_mulVec, h1, one_mulVec]

theorem core (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.det ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.det ≠ 0 ∧ (∀ i j, i < j → P i j = 0) ∧ ∃ d0 : Fin n → 𝕜, P * (Aᴴ * A) * Pᴴ = diagonal d0 := by
  have hS : (Aᴴ * A).PosDef := PosDef.conjTranspose_mul_self A (inj A hA)
  exact ⟨LDL.lowerInv hS, (isUnit_det_of_invertible (LDL.lowerInv hS)).ne_zero, fun i j h => LDL.isLowerTriangular_lowerInv hS (OrderDual.toDual_lt_toDual.2 h),
    LDL.diagEntries hS, (LDL.diag_eq_lowerInv_conj hS).symm⟩

theorem main : IwasawaDecompositionExists := by
  intro 𝕜 _ n g
  have hgd : (g.inv).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det g.inv_val
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  obtain ⟨P, hPd, hP0, d0, hd⟩ := core g.inv hgd
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g.inv * Pᴴ := ⟨_, rfl⟩
  have hQQ : Qᴴ * Q = diagonal d0 := by
    rw [hQ, conjTranspose_mul, conjTranspose_conjTranspose, ← hd]; simp only [Matrix.mul_assoc]
  have hQd : Q.det ≠ 0 := by
    rw [hQ, det_mul, det_conjTranspose]; exact mul_ne_zero hgd (star_ne_zero.2 hPd)
  have hd0 : ∀ i, d0 i ≠ 0 := by
    have h1 : (diagonal d0).det ≠ 0 := by
      rw [← hQQ, det_mul, det_conjTranspose]; exact mul_ne_zero (star_ne_zero.2 hQd) hQd
    rw [det_diagonal] at h1
    exact fun i => Finset.prod_ne_zero_iff.mp h1 i (Finset.mem_univ i)
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℝ, r = fun i => ∑ k, ‖Q k i‖ ^ 2 := ⟨_, rfl⟩
  have hdr : ∀ i, d0 i = (r i : 𝕜) := by
    intro i
    have h1 := congrFun (congrFun hQQ i) i
    rw [diagonal_apply_eq, Matrix.mul_apply] at h1
    rw [← h1, hr]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  have hr0 : ∀ i, 0 < r i := by
    intro i
    have h1 : 0 ≤ r i := by rw [hr]; positivity
    refine lt_of_le_of_ne h1 fun h2 => hd0 i ?_
    rw [hdr, ← h2]; simp
  obtain ⟨s, hs⟩ : ∃ s : Fin n → 𝕜, s = fun i => (((Real.sqrt (r i))⁻¹ : ℝ) : 𝕜) := ⟨_, rfl⟩
  have hs0 : ∀ i, s i ≠ 0 := fun i => by
    rw [hs]; simp only; exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 (hr0 i)).ne'
  have hss : ∀ i, star (s i) = s i := fun i => by rw [hs]; simp
  have hsds : ∀ i, s i * d0 i * s i = 1 := fun i => by
    rw [hdr, hs]; simp only
    have hq := (Real.sqrt_pos.2 (hr0 i)).ne'
    have : (Real.sqrt (r i))⁻¹ * r i * (Real.sqrt (r i))⁻¹ = 1 := by
      nth_rewrite 2 [← Real.mul_self_sqrt (hr0 i).le]; field_simp
    exact_mod_cast this
  obtain ⟨U, hU⟩ : ∃ U, U = Q * diagonal s := ⟨_, rfl⟩
  have hUU : Uᴴ * U = 1 := by
    have e : (diagonal s)ᴴ = diagonal s := by rw [diagonal_conjTranspose]; congr 1; funext i; exact hss i
    rw [hU, conjTranspose_mul, e, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQQ, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← mul_assoc]; exact hsds i
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hUU
  have hPii : ∀ i, P i i ≠ 0 := by
    have h := det_of_lowerTriangular P (fun i j h => hP0 i j h)
    rw [h] at hPd
    exact fun i => Finset.prod_ne_zero_iff.mp hPd i (Finset.mem_univ i)
  let o : GL (Fin n) 𝕜 := ⟨Uᴴ, U, hUU, hUU'⟩
  let t : Fin n → 𝕜ˣ := fun i => Units.mk0 (star (P i i) * s i) (mul_ne_zero (star_ne_zero.2 (hPii i)) (hs0 i))
  refine ⟨g * o⁻¹ * (dg t)⁻¹, t, o, ?_, ?_, by group⟩
  · intro a b hba
    have e1 : (g * o⁻¹ * (dg t)⁻¹).val = Pᴴ * diagonal s * diagonal fun i => ((t i)⁻¹ : 𝕜ˣ).val := by
      show g.val * U * (diagonal fun i => ((t i)⁻¹ : 𝕜ˣ).val) = _
      rw [hU, hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.val_inv, Matrix.one_mul]
    rw [e1, Matrix.mul_assoc, diagonal_mul_diagonal, mul_diagonal, conjTranspose_apply]
    rcases hba.lt_or_eq with h | h
    · rw [if_neg (ne_of_gt h), hP0 b a h, star_zero, zero_mul]
    · subst h
      rw [if_pos rfl, ← mul_assoc]
      exact (t b).mul_inv
  · show Uᴴ * Uᴴᴴ = 1
    rw [conjTranspose_conjTranspose]; exact hUU

end GeneralLinearForms.Proofs₂.ArchimedeanIwasawaDecomposition₂
