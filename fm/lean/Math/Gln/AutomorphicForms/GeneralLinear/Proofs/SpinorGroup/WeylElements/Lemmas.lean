import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.WeylElements.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLongWeylElement
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem ss (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; simp

theorem lin (H : Rel R n) (I : Finset (Fin n)) (x y : Fin n → R) (t : R) :
    pr (eM R + fM R) I * (lc (eM R) x + lc (fM R) y + t • pM R n) = (-1 : R) ^ I.card •
      ((lc (eM R) (fun i => if i ∈ I then -y i else x i) + lc (fM R) (fun i => if i ∈ I then -x i else y i)
        + t • pM R n) * pr (eM R + fM R) I) := by
  simp only [lc, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, weylProduct_mul_eM H, weylProduct_mul_fM H,
    pr_eM_add_fM_mul_pM H, smul_add, Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · simp only [hi, if_true, neg_mul, smul_neg, neg_smul]
      rw [smul_comm (x i), add_comm, smul_comm (y i)]
    · simp only [hi, if_false]
      rw [smul_comm (x i), smul_comm (y i)]
  · rw [smul_comm]

theorem inV_smul {d : Bool} (s : R) {A : SpinorMatrix R n} (h : InV d A) : InV d (s • A) := by
  obtain ⟨x, y, t, rfl, ht⟩ := h
  refine ⟨s • x, s • y, s * t, ?_, fun hd => by rw [ht hd, mul_zero]⟩
  simp [lc, smul_add, Finset.smul_sum, smul_smul]

theorem w_mem (H : Rel R n) (d : Bool) (I : Finset (Fin n)) : wI R I ∈ SpinorNormaliser R n d := by
  intro A
  constructor
  · rintro ⟨x, y, t, rfl, ht⟩
    have h := lin H I (fun i => if i ∈ I then -y i else x i) (fun i => if i ∈ I then -x i else y i) t
    have e1 : (fun i => if i ∈ I then -(if i ∈ I then -x i else y i) else (if i ∈ I then -y i else x i)) = x := by
      funext i; by_cases hi : i ∈ I <;> simp [hi]
    have e2 : (fun i => if i ∈ I then -(if i ∈ I then -y i else x i) else (if i ∈ I then -x i else y i)) = y := by
      funext i; by_cases hi : i ∈ I <;> simp [hi]
    rw [e1, e2, ← w_val H] at h
    have h2 : (lc (eM R) x + lc (fM R) y + t • pM R n) * (wI R I).val = (-1 : R) ^ I.card • ((wI R I).val *
        (lc (eM R) (fun i => if i ∈ I then -y i else x i) + lc (fM R) (fun i => if i ∈ I then -x i else y i)
        + t • pM R n)) := by rw [h, smul_smul, ss, one_smul]
    rw [mul_assoc, h2, mul_smul_comm, Units.inv_mul_cancel_left]
    exact inV_smul _ ⟨_, _, t, rfl, ht⟩
  · rintro ⟨x, y, t, h, ht⟩
    have h1 : A * (wI R I).val = (wI R I).val * (lc (eM R) x + lc (fM R) y + t • pM R n) := by
      rw [← h, mul_assoc, Units.mul_inv_cancel_left]
    rw [w_val H, lin H, ← smul_mul_assoc, ← w_val H] at h1
    rw [(wI R I).isUnit.mul_left_inj.1 h1]
    exact inV_smul _ ⟨_, _, t, rfl, ht⟩

theorem lc_single (γ : Fin n → SpinorMatrix R n) (i : Fin n) : lc γ (Pi.single i 1) = γ i := by
  simp [lc, Pi.single_apply, ite_smul]

theorem fW1 (H : Rel R n) (i : Fin n) : fM R i * pr (eM R + fM R) Finset.univ =
    -((-1 : R) ^ (Finset.univ : Finset (Fin n)).card • (pr (eM R + fM R) Finset.univ * eM R i)) := by
  rw [weylProduct_mul_eM H, if_pos (Finset.mem_univ _), smul_smul, ss, one_smul, neg_mul, neg_neg]

theorem fW (H : Rel R n) (y : Fin n → R) : lc (fM R) y * pr (eM R + fM R) Finset.univ =
    -((-1 : R) ^ (Finset.univ : Finset (Fin n)).card • (pr (eM R + fM R) Finset.univ * lc (eM R) y)) := by
  simp only [lc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, fW1 H, Finset.smul_sum, smul_neg,
    Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]

theorem det_transposeInv₂ {m : ℕ} (g : GL (Fin m) R) : GeneralLinearGroup.det (transposeInverse₃ g) = (GeneralLinearGroup.det g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  simp only [Units.val_mul, GeneralLinearGroup.val_det_apply, Units.val_one]
  show (g.invᵀ).det * g.val.det = 1
  rw [det_transpose, ← det_mul, g.inv_val, det_one]

end GeneralLinearForms.Proofs₂.SpinorLongWeylElement
