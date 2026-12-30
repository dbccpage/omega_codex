import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.ConstantTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.EchelonForm

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F
open scoped Classical
theorem submatrix_equiv_pow {R I J : Type} [CommRing R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (σ : J ≃ I) (M : Matrix I I R) (n : ℕ) : (M.submatrix σ σ) ^ n = (M ^ n).submatrix σ σ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ, submatrix_mul_equiv]
theorem symplectic_form_smul_left {R : Type} [CommRing R] {h : ℕ} (c : R) (u v : Fin h ⊕ Fin h → R) : SurfaceGroupOuterActions.mu (c • u) v = c * SurfaceGroupOuterActions.mu u v := by
  simp only [SurfaceGroupOuterActions.mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplectic_form_neg_right {R : Type} [CommRing R] {h : ℕ} (u v : Fin h ⊕ Fin h → R) : SurfaceGroupOuterActions.mu u (-v) = -SurfaceGroupOuterActions.mu u v := by
  simp only [SurfaceGroupOuterActions.mu, Pi.neg_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
variable {k I : Type} [Field k] [Fintype I] {α β : k}
variable (α β) in
def fs_th (A : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (z : I → PolynomialPowerSeries k⟦X⟧) : I → PolynomialPowerSeries k⟦X⟧ := D0 α β ∘ z - A *ᵥ z
theorem connection_mulVec_gauge {A g : Matrix I I (PolynomialPowerSeries k⟦X⟧)} {μ : I → k} (H : ∀ a b, D0 α β (g a b) - (A * g) a b = μ b • g a b) (y) : fs_th α β A (g *ᵥ y) = g *ᵥ fun b => D0 α β (y b) + μ b • y b := funext fun a => by
  have : ∀ b, a0 α β (g a b) = μ b • g a b + (A * g) a b := fun b => eq_add_of_sub_eq (H a b)
  show a0 α β _ - _ = _
  simp only [mulVec_mulVec]
  simp only [mulVec, dotProduct, map_sum, a0_mul₂, this, ← Finset.sum_sub_distrib, ← a0_eq_D0, Algebra.smul_def]
  exact Finset.sum_congr rfl fun b _ => by ring
variable [CharZero k] [IsAlgClosed k]
theorem exists_diagonalizing_gauge_power_traces (a0' : α ≠ 0) (A : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (h : ∀ a b i n, cf i (n + 1) 0 (A a b) = 0) : ∃ (μ : I → k) (g : Matrix I I (PolynomialPowerSeries k⟦X⟧)), IsUnit g ∧ (∀ a b, D0 α β (g a b) - (A * g) a b = μ b • g a b) ∧
    ∀ n : ℕ, ∑ b, (-μ b) ^ n = ((A.map (cf 0 0 0)) ^ n).trace := by
  let e := Fintype.equivFin I
  obtain ⟨μ, g, u, o, t⟩ := existsEigenbasis_holds k α β _ a0' (-A.submatrix e.symm e.symm) fun a b i n => by simp [h]
  refine ⟨μ ∘ e, g.submatrix e e, u.map (reindexAlgEquiv k _ e.symm), fun a b => ?_, fun n => ?_⟩
  · have := congrFun₂ o (e a) (e b)
    simp only [Tm, mul_apply, ← e.sum_comp, Matrix.add_apply, of_apply, Matrix.neg_apply, submatrix_apply, e.symm_apply_apply, neg_mul, Matrix.zero_apply, Pi.zero_apply, Function.comp] at this ⊢
    linear_combination (norm := module) this
  · have t' := t n
    rw [show (-A.submatrix e.symm e.symm).map (cf 0 0 0) = (-1 : k) • ((A.map (cf 0 0 0)).submatrix e.symm e.symm) from Matrix.ext fun _ _ => by simp, smul_pow, trace_smul, submatrix_equiv_pow,
      show ((A.map (cf 0 0 0) ^ n).submatrix e.symm e.symm).trace = (A.map (cf 0 0 0) ^ n).trace from e.symm.sum_comp fun a => (A.map (cf 0 0 0) ^ n) a a] at t'
    calc ∑ b, (-(μ ∘ e) b) ^ n = (-1) ^ n * ∑ b, μ (e b) ^ n := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => neg_pow _ _
      _ = (-1) ^ n * ∑ a, μ a ^ n := by rw [e.sum_comp fun a => μ a ^ n]
      _ = _ := by rw [t', smul_eq_mul, ← mul_assoc, ← mul_pow]; simp
theorem fs_st (a0' : α ≠ 0) (μ : I → k) {ρ : I → PolynomialPowerSeries k⟦X⟧} (r0 : ρ ≠ 0) (h : ∀ y, ρ ⬝ᵥ y = 0 → ρ ⬝ᵥ (fun b => D0 α β (y b) + μ b • y b) = 0) : ∃ (y : PolynomialPowerSeries k⟦X⟧) (q : I → _) (ω : k),
    ρ = y • q ∧ ∀ b, D0 α β (q b) = (μ b - ω) • q b := by
  let e := Fintype.equivFin I
  have d : ∀ x, (ρ ∘ e.symm) ⬝ᵥ x = ρ ⬝ᵥ (x ∘ e) := fun x => comp_equiv_symm_dotProduct ..
  obtain ⟨S, hS⟩ : ∃ S : Submodule (PolynomialPowerSeries k⟦X⟧) _, ∀ x, x ∈ S ↔ (ρ ∘ e.symm) ⬝ᵥ x = 0 := ⟨LinearMap.ker (dotProductBilin (PolynomialPowerSeries k⟦X⟧) (PolynomialPowerSeries k⟦X⟧) (ρ ∘ e.symm)), fun _ => .rfl⟩
  obtain ⟨s, t, N, ν, ω, p, q, p1, q1, -, p2, q2, q3, q4, -⟩ := st_of saturatedStableFree_holds k α β _ a0' (μ ∘ e.symm) S fun x => ⟨fun f f0 o => by simpa [hS, f0] using o, fun o => by
    rw [hS, d] at o ⊢
    simpa [Function.comp_def] using h _ o⟩
  obtain ⟨y, hy⟩ := q4 (ρ ∘ e.symm) (funext fun c => (hS _).1 (p2.ge ⟨Pi.single c 1, mulVec_single_one p c⟩))
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (show ρ ∘ e.symm ≠ 0 from fun o => r0 (funext fun a => by simpa using congrFun o (e a)))
  have pr : ∀ i x, (ρ ∘ e.symm) b * (q *ᵥ x) i = q i b * (ρ ∘ e.symm) ⬝ᵥ x := fun i x => by
    have := congrFun (q2.le ((hS ((ρ ∘ e.symm) b • x - Pi.single b ((ρ ∘ e.symm) ⬝ᵥ x))).2 (by rw [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, sub_self]))) i
    rw [mulVecLin_apply, mulVec_sub, mulVec_smul] at this
    exact sub_eq_zero.1 ((congrArg _ (dotProduct_single ..).symm).trans this)
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, y i * q i b ≠ 0 from (congrFun hy b).symm.trans_ne hb)
  obtain ⟨x, hx⟩ := q3 (Pi.single i (X ^ N * 1)) fun a => by
    by_cases o : a = i
    · rw [o, Pi.single_eq_same]; exact (hasOrderAtLeast_X_pow_mul (n := 0)).2
    · rw [Pi.single_eq_of_ne o]; exact fun _ _ _ _ => polynomialPowerSeries_coeff_zero
  have z : ∀ j ≠ i, ∀ a, q j a = 0 := fun j o a => by
    have u := pr i x
    have v := pr j x
    rw [hx, Pi.single_eq_same] at u
    rw [hx, Pi.single_eq_of_ne o, mul_zero, eq_comm, mul_eq_zero_iff_right (right_ne_zero_of_mul (u ▸ mul_ne_zero hb (by simp [X_ne_zero])))] at v
    simpa only [v, zero_mul, mulVec_single_one, col_apply, mul_eq_zero_iff_left hb] using pr j (Pi.single a 1)
  refine ⟨y i, q i ∘ e, ω i, funext fun a => ?_, fun a => ?_⟩
  · simpa using (congrFun hy (e a)).trans (show ∑ j, y j * q j (e a) = _ from Finset.sum_eq_single i (fun j _ o => mul_eq_zero_of_right _ (z j o _)) (by simp))
  · have := congrFun₂ (Tm_eq_zero_of_isWeightZeroMatrix q1) i (e a)
    simp only [Tm_apply₂, a0_eq_D0, Function.comp, e.symm_apply_apply, Matrix.zero_apply] at this ⊢
    linear_combination (norm := module) this
end ProPGrothendieck.SO.A.U
