import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.DeterminantNormBound

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDeterminantBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries

variable {𝕜 : Type} [RCLike 𝕜]

lemma norm_det_eq_one_of_unitary₂ {n : ℕ} (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) : ‖o.val.det‖ = 1 := by
  have h : o.val.det * star o.val.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, ho, Matrix.det_one]
  rw [RCLike.star_def, RCLike.mul_conj] at h
  have h2 : ‖o.val.det‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg o.val.det]

lemma det_uni {n : ℕ} (y : GL (Fin n) 𝕜) (hy : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_upperTriangular (M := y.val) (fun a b hab => by
    have hab' : b < a := hab
    rw [hy a b (le_of_lt hab'), if_neg (ne_of_gt hab')])]
  exact Finset.prod_eq_one fun l _ => by simp [hy l l le_rfl]

lemma det_x {n : ℕ} (x y o : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (hy : Uni y) (ho : IsUnitaryGL o) (hx : x = y * dg t * o) :
    ‖(dt x).val‖ = ∏ i, ‖(t i).val‖ := by
  have : (dt x).val = x.val.det := rfl
  rw [this, hx, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_uni y hy, norm_mul, norm_det_eq_one_of_unitary₂ o ho, one_mul, mul_one]
  simp [dg, Matrix.det_diagonal]

def Pi' {n : ℕ} (t : Fin n → 𝕜ˣ) : ℝ := ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) else 1)

lemma Pi_one {n : ℕ} (t : Fin n → 𝕜ˣ) : 1 ≤ Pi' t := by
  refine Finset.one_le_prod₀ fun i _ => ?_
  split_ifs
  · linarith [norm_nonneg (rt t i).val]
  · exact le_rfl

lemma Pi_pow {n : ℕ} (t : Fin n → 𝕜ˣ) (N : ℕ) :
    ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ N else 1) = Pi' t ^ N := by
  rw [Pi', ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma step {n : ℕ} (t : Fin n → 𝕜ˣ) (i : Fin n) (h : i.val + 1 < n) : ‖(t i).val‖ ≤ Pi' t * ‖(t ⟨i.val + 1, h⟩).val‖ := by
  have h1 : ‖(rt t i).val‖ ≤ Pi' t := by
    have h2 : (if i.val + 1 < n then (1 + ‖(rt t i).val‖) else 1) ≤ Pi' t := by
      rw [Pi', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      refine le_mul_of_one_le_right (by split_ifs <;> positivity) (Finset.one_le_prod₀ fun k _ => ?_)
      split_ifs
      · linarith [norm_nonneg (rt t k).val]
      · exact le_rfl
    rw [if_pos h] at h2
    linarith
  have h3 : ‖(t i).val‖ = ‖(rt t i).val‖ * ‖(t ⟨i.val + 1, h⟩).val‖ := by
    rw [← norm_mul, ← Units.val_mul, rt, dif_pos h]; simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

lemma chain {m : ℕ} (t : Fin (m + 1) → 𝕜ˣ) (i : Fin (m + 1)) : ‖(t 0).val‖ ≤ Pi' t ^ m * ‖(t i).val‖ := by
  have h : ∀ (k : ℕ) (hk : k < m + 1), ‖(t 0).val‖ ≤ Pi' t ^ k * ‖(t ⟨k, hk⟩).val‖ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (step t ⟨k, by omega⟩ hk) (pow_nonneg (zero_le_one.trans (Pi_one t)) _)
  refine (h i.val i.isLt).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Pi_one t) (by omega)) (norm_nonneg _)

lemma last_le {m : ℕ} (t : Fin (m + 1) → 𝕜ˣ) :
    ‖(t (Fin.last m)).val‖ ≤ (∏ i, ‖(t i).val‖) * Pi' t ^ (m * m) * (‖(t 0).val‖⁻¹) ^ m := by
  have h0 : 0 < ‖(t 0).val‖ := norm_pos_iff.mpr (t 0).ne_zero
  have hP := zero_le_one.trans (Pi_one t)
  have h1 : ‖(t 0).val‖ ^ m ≤ Pi' t ^ (m * m) * ∏ i : Fin m, ‖(t i.castSucc).val‖ := by
    calc ‖(t 0).val‖ ^ m = ∏ _i : Fin m, ‖(t 0).val‖ := by simp
      _ ≤ ∏ i : Fin m, (Pi' t ^ m * ‖(t i.castSucc).val‖) :=
        Finset.prod_le_prod₀ (fun _ _ => h0.le) fun i _ => chain t _
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [pow_mul]
  rw [Fin.prod_univ_castSucc, inv_pow]
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h0 m)]
  calc _ ≤ ‖(t (Fin.last m)).val‖ * (Pi' t ^ (m * m) * ∏ i : Fin m, ‖(t i.castSucc).val‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.IwasawaDeterminantBound
