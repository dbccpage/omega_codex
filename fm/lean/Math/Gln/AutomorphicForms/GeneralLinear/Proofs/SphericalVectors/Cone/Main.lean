import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Cone.Determinants

open NumberField IsDedekindDomain Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalVectorCone
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SphericalVectors

section pure
variable {K : Type} [NormedField K] {n : ℕ} {y y' κ : Matrix (Fin n) (Fin n) K} {t : Fin n → K} (O : Subring K) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1)
  (hy : ∀ a b : Fin n, b ≤ a → y a b = if a = b then 1 else 0) (hy' : ∀ a b : Fin n, b ≤ a → y' a b = if a = b then 1 else 0)
  (hz : ∀ i b, y (Fin.rev i) b = ∑ l, y' i l * t l * κ l b) (hκ : ∀ a b, κ a b ∈ O)

include hO hy hy' hz hκ in
theorem c1 (m : ℕ) : 1 ≤ ‖∏ i : I n m, t i.1‖ := by
  have h := congrArg norm (one_eq hy hy' hz m)
  rw [norm_one, norm_mul] at h
  have hc : ‖(mC κ m).det‖ ≤ 1 := (hO _).1 (det_mem O _ fun i j => hκ _ _)
  calc (1 : ℝ) = _ := h
    _ ≤ ‖∏ i : I n m, t i.1‖ * 1 := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = _ := mul_one _

include hO hy hy' hz hκ in
theorem step (m : ℕ) (h1 : ‖∏ i : I n m, t i.1‖ = 1) (hP : ∀ i : Fin n, m + 1 ≤ i.val → ∀ b, y (Fin.rev i) b ∈ O) :
    ∀ i : Fin n, m ≤ i.val → ∀ b, y (Fin.rev i) b ∈ O := by
  have h := congrArg norm (one_eq hy hy' hz m)
  rw [norm_one, norm_mul, h1, one_mul] at h
  have hd0 : (mC κ m).det ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact one_ne_zero h
  have hdi : ((mC κ m).det)⁻¹ ∈ O := by rw [hO, norm_inv, ← h, inv_one]
  have hA : ∀ i j, mA y m i j ∈ O := by
    intro i j
    by_cases hij : i.1 ≤ j.1
    · simp only [mA, of_apply]
      rw [hy _ _ (Fin.rev_le_rev.2 hij)]
      split_ifs
      · exact O.one_mem
      · exact O.zero_mem
    · exact hP i.1 (lt_of_le_of_lt j.2 (Fin.lt_def.1 (not_le.1 hij))) _
  have hB : ∀ i l, mB y' t m i l ∈ O := by
    intro i l
    have e : mA y m * (mC κ m).adjugate = (mC κ m).det • mB y' t m := by
      rw [mA_eq_mB_mul_mC hy' hz, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    have e2 := congrFun (congrFun e i) l
    rw [Matrix.smul_apply, smul_eq_mul] at e2
    have e3 : mB y' t m i l = ((mC κ m).det)⁻¹ * (mA y m * (mC κ m).adjugate) i l := by
      rw [e2, inv_mul_cancel_left₀ hd0]
    rw [e3]
    exact O.mul_mem hdi (mul_mem O _ _ hA (adj_mem O _ fun a b => hκ _ _) _ _)
  intro i hi b
  rw [row hy' hz m ⟨i, hi⟩ b]
  exact O.sum_mem fun l _ => O.mul_mem (hB _ _) (hκ _ _)

include hO hy hy' hz hκ in
theorem c2 (h1 : ∀ m, ‖∏ i : I n m, t i.1‖ = 1) (a b : Fin n) : y a b ∈ O := by
  have key : ∀ d m : ℕ, m + d = n → ∀ i : Fin n, m ≤ i.val → ∀ b, y (Fin.rev i) b ∈ O := by
    intro d
    induction d with
    | zero => intro m hm i hi; exact absurd i.2 (by omega)
    | succ d ih => intro m hm; exact step O hO hy hy' hz hκ m (h1 m) (ih (m + 1) (by omega))
  have := key n 0 (by omega) (Fin.rev a) (Nat.zero_le _) b
  rwa [Fin.rev_rev] at this
end pure

theorem prod_eq {K : Type} [CommMonoid K] {n : ℕ} (t : Fin n → K) (m : ℕ) : ∏ i : Fin n with m ≤ i.val, t i = ∏ i : I n m, t i.1 :=
  Finset.prod_subtype _ (by simp) _

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → AdelicAnalysis.St_cmp → St_cone := by
  intro hb _ _ k _ _ v n y y' κ t hy hy' hκ he
  have hO : ∀ x, x ∈ (v.adicCompletionIntegers k).toSubring ↔ ‖x‖ ≤ 1 := fun x => (((hb k).nrm v x).1).symm
  have hκ' : ∀ a b, κ.val a b ∈ (v.adicCompletionIntegers k).toSubring := by
    obtain ⟨κ0, rfl⟩ := hκ
    intro a b
    exact (κ0.val a b).2
  have hz : ∀ i b, y.val (Fin.rev i) b = ∑ l, y'.val i l * (t l).val * κ.val l b := by
    intro i b
    have h : ((wl n : GL (Fin n) (v.adicCompletion k)).val * y.val) i b = (y'.val * (dg t).val * κ.val) i b := by
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, he]
    have hl : ((wl n : GL (Fin n) (v.adicCompletion k)).val * y.val) i b = y.val (Fin.rev i) b := by
      simp [wl, Matrix.mul_apply, Matrix.one_apply]
    rw [← hl, h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [dg, Matrix.mul_diagonal]
  refine ⟨fun m => ?_, fun h1 a b => ?_⟩
  · rw [prod_eq]; exact c1 _ hO hy hy' hz hκ' m
  · exact (hO _).1 (c2 _ hO hy hy' hz hκ' (fun m => by rw [← prod_eq (fun i => (t i).val)]; exact h1 m) a b)

end GeneralLinearForms.Proofs₂.SphericalVectorCone
