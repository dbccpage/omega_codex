import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.DescentStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.SumOfCharacters
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescentSumAtP
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem matrix_fin_one_mul_comm (A B : Matrix (Fin 1) (Fin 1) ℂ) : A * B = B * A := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_one]
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]

theorem matrix_fin_one_transpose (A : Matrix (Fin 1) (Fin 1) ℂ) : Aᵀ = A := by
  ext i j
  rw [Matrix.transpose_apply, Subsingleton.elim i j]

theorem matrix_fin_one_pow_apply₂ (A : Matrix (Fin 1) (Fin 1) ℂ) (k : ℕ) : (A ^ k) 0 0 = A 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem matrix_fin_one_mul_apply₂ (A B : Matrix (Fin 1) (Fin 1) ℂ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_one]

theorem n_zero1 (U : WD x 1) : U.N = 0 := by
  obtain ⟨k, hk⟩ := U.nil
  have h0 : U.N 0 0 = 0 := by
    have := matrix_fin_one_pow_apply₂ U.N k
    rw [hk] at this
    exact pow_eq_zero_iff'.1 this.symm |>.1
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h0]
  rfl

theorem rho_inv_one (U : WD x 1) (w : x.W) : U.ρ w⁻¹ = 1 ↔ U.ρ w = 1 := by
  constructor
  · intro h
    calc U.ρ w = U.ρ w * U.ρ w⁻¹ := by rw [h, mul_one]
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  · intro h
    calc U.ρ w⁻¹ = U.ρ w⁻¹ * U.ρ w := by rw [h, mul_one]
      _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

def characterDual (U : WD x 1) : WD x 1 where
  ρ := { toFun := fun w => U.ρ w⁻¹
         map_one' := by simp
         map_mul' := fun a b => by rw [_root_.mul_inv_rev, map_mul, matrix_fin_one_mul_comm] }
  N := 0
  smooth := by
    have e : {w : x.W | U.ρ w⁻¹ = 1} = {w | U.ρ w = 1} := by
      ext w; exact rho_inv_one U w
    show IsOpen {w : x.W | U.ρ w⁻¹ = 1}
    rw [e]; exact U.smooth
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => U.ss w⁻¹

theorem characterDual_rho (U : WD x 1) (w : x.W) : (characterDual U).ρ w = U.ρ w⁻¹ := rfl

theorem isDual_characterDual (U : WD x 1) : WD.IsDual U (characterDual U) := by
  refine ⟨1, ?_, fun w => ?_⟩
  · rw [n_zero1 U]; simp [characterDual]
  · rw [Units.val_one, mul_one, matrix_fin_one_transpose, characterDual_rho, ← map_mul, mul_inv_cancel, map_one]

theorem sum_of_mat {U : Fin n → WD x 1} {V : WD x n} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hN : V.N * P.val = P.val * diagonal (fun i => (U i).N 0 0))
    (hρ : ∀ w, V.ρ w * P.val = P.val * diagonal (fun i => (U i).ρ w 0 0)) : WD.IsSum U 0 V := by
  let col : Fin n → Matrix (Fin n) (Fin 1) ℂ := fun i a _ => P.val a i
  have key : ∀ c : Fin n → ℂ, P.val *ᵥ c = ∑ i, col i *ᵥ (fun _ => c i) := by
    intro c; ext a
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, col]
  refine ⟨by simp, col, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro y _
    have hy : y = P.val *ᵥ (P⁻¹.val *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rw [hy, key]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨fun _ => (P⁻¹.val *ᵥ y) i, rfl⟩
  · ext a k
    have := congrFun (congrFun hN a) i
    rw [Matrix.mul_diagonal] at this
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim k 0]
    simpa [Matrix.mul_apply, col] using this
  · ext a k
    have := congrFun (congrFun (hρ w) a) i
    rw [Matrix.mul_diagonal] at this
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim k 0,
      Pi.zero_apply, ArtinGaloisProofs.InductionLocalCompatibility.nrm_zero', one_smul]
    simpa [Matrix.mul_apply, col] using this

theorem sum_perm {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (σ : Equiv.Perm (Fin n)) :
    WD.IsSum (fun j => U (σ j)) 0 V := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ⟨hn, fun i => j (σ i), ?_, fun i => hj (σ i)⟩
  rw [← hsp]
  exact Equiv.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin) σ

theorem dual_sum {U : Fin n → WD x 1} {V V' : WD x n} (h : WD.IsSum U 0 V) (hd : WD.IsDual V V') :
    ∃ U' : Fin n → WD x 1, WD.IsSum U' 0 V' ∧ ∀ j, WD.IsDual (U j) (U' j) := by
  obtain ⟨P, hN, hρ⟩ := ArtinGaloisProofs.InductionLocalCompatibility.sum_mat h
  have hVN : V.N = 0 := by
    have h1 : V.N * P.val = 0 := by rw [hN]; simp [n_zero1]
    simpa using congrArg (· * P⁻¹.val) h1
  obtain ⟨Bm, hB1, hB2⟩ := hd
  have hV'N : V'.N = 0 := by
    rw [hVN, Matrix.transpose_zero, Matrix.zero_mul, zero_eq_neg] at hB1
    simpa using congrArg (Bm⁻¹.val * ·) hB1
  have hQ : IsUnit (P.valᵀ * Bm.val) := ((Matrix.isUnit_transpose _).2 P.isUnit).mul Bm.isUnit
  set Q := hQ.unit with hQdef
  have hQv : Q.val = P.valᵀ * Bm.val := rfl
  let Dg : x.W → Matrix (Fin n) (Fin n) ℂ := fun w => diagonal (fun i => (U i).ρ w 0 0)
  have hDD : ∀ w, Dg w⁻¹ * Dg w = 1 := fun w => by
    simp only [Dg, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; ext i
    rw [← matrix_fin_one_mul_apply₂, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hQρ : ∀ w, Q.val * V'.ρ w = Dg w⁻¹ * Q.val := fun w => by
    have ht : P.valᵀ * (V.ρ w)ᵀ = Dg w * P.valᵀ := by
      rw [← Matrix.transpose_mul, hρ w, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have h1 : Dg w * Q.val * V'.ρ w = Q.val := by
      rw [hQv, ← mul_assoc, ← ht, mul_assoc, mul_assoc, ← mul_assoc (V.ρ w)ᵀ, hB2 w]
    calc Q.val * V'.ρ w = Dg w⁻¹ * (Dg w * Q.val * V'.ρ w) := by
          rw [← mul_assoc, ← mul_assoc, hDD, one_mul]
      _ = Dg w⁻¹ * Q.val := by rw [h1]
  refine ⟨fun i => characterDual (U i), sum_of_mat Q⁻¹ ?_ (fun w => ?_), fun j => isDual_characterDual (U j)⟩
  · rw [hV'N]; simp [characterDual]
  · have e1 : V'.ρ w * Q⁻¹.val = Q⁻¹.val * (Q.val * V'.ρ w) * Q⁻¹.val := by
      rw [← mul_assoc (Q⁻¹.val), Units.inv_mul, one_mul]
    rw [e1, hQρ w, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    rfl

end ArtinGaloisProofs.DescentSumAtP
