import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.EpsilonOfSums
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix
variable {x : LocalCorrespondence.LF}

def linearEquivOfInverseMatrices {ι : Type*} [Fintype ι] [DecidableEq ι] (M M' : Matrix ι ι ℂ) (h : M * M' = 1) (h' : M' * M = 1) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  LinearEquiv.ofLinear M.mulVecLin M'.mulVecLin
    (LinearMap.ext fun f => by simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, h, one_mulVec,
      LinearMap.id_apply])
    (LinearMap.ext fun f => by simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, h', one_mulVec,
      LinearMap.id_apply])

theorem intertwines_eqvM {ι : Type*} [Fintype ι] [DecidableEq ι] (M M' : Matrix ι ι ℂ) (h : M * M' = 1) (h' : M' * M = 1)
    {A B : Matrix ι ι ℂ} (hAB : M * A = B * M) : IntertwinesMatrices (linearEquivOfInverseMatrices M M' h h') A B := by
  intro f
  show M *ᵥ (A *ᵥ f) = B *ᵥ (M *ᵥ f)
  rw [mulVec_mulVec, mulVec_mulVec, hAB]

theorem isTensor_intertwines_diagonal {m k l : ℕ} {V : WD x m} {P : WD x k} {T : WD x l} (c : Fin k → WD x 1) (hP : (diagonalWeilDeligne c).Iso P)
    (h : V.IsTensorProductWD P T) : ∃ e : (Fin m × Fin k → ℂ) ≃ₗ[ℂ] (Fin l → ℂ),
      (∀ w, IntertwinesMatrices e (V.ρ w ⊗ₖ (diagonalWeilDeligne c).ρ w) (T.ρ w)) ∧
      IntertwinesMatrices e (V.N ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) + (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (diagonalWeilDeligne c).N) T.N := by
  obtain ⟨e, he, heN⟩ := isTensor_intertwines_kronecker h
  obtain ⟨X, hXN, hX⟩ := hP
  let M := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ X.val
  let M' := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (X⁻¹ : GL (Fin k) ℂ).val
  have hM : M * M' = 1 := by
    simp only [M, M', ← mul_kronecker_mul, one_mul, Units.mul_inv, one_kronecker_one]
  have hM' : M' * M = 1 := by
    simp only [M, M', ← mul_kronecker_mul, one_mul, Units.inv_mul, one_kronecker_one]
  refine ⟨(linearEquivOfInverseMatrices M M' hM hM').trans e, fun w => ?_, ?_⟩
  · refine IntertwinesMatrices.trans _ _ (intertwines_eqvM M M' hM hM' ?_) (he w)
    simp only [M, ← mul_kronecker_mul, one_mul, mul_one]
    rw [hX w]
  · refine IntertwinesMatrices.trans _ _ (intertwines_eqvM M M' hM hM' ?_) heN
    simp only [M, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one]
    rw [hXN, diagonal_weilDeligne_monodromy]

theorem diag_L {m k l : ℕ} {V : WD x m} {P : WD x k} {T : WD x l} (c : Fin k → WD x 1) (hP : (diagonalWeilDeligne c).Iso P)
    (h : V.IsTensorProductWD P T) (Φ : x.W) (s : ℂ) :
    T.WeilDeligneLFactorInv Φ s = ∏ i, (weilDeligneTwistByChar V (c i)).WeilDeligneLFactorInv Φ s ∧
    gR (fun w => T.ρ w) T.N Φ s = ∏ i, gR (fun w => (weilDeligneTwistByChar V (c i)).ρ w) (weilDeligneTwistByChar V (c i)).N Φ s ∧
    T.tr = ∑ i, (weilDeligneTwistByChar V (c i)).tr := by
  obtain ⟨e, he, heN⟩ := isTensor_intertwines_diagonal c hP h
  obtain ⟨h1, h2, h3⟩ := kron_diag_formulas V c Φ s
  refine ⟨?_, ?_, ?_⟩
  · rw [invLFactor_eq_matrix_factor, IntertwinesMatrices.gL e he heN, h1]
  · rw [IntertwinesMatrices.gR e he heN, h2]
  · funext w
    rw [Finset.sum_apply, ← h3 w]
    exact (he w).trace

theorem loc_out {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : LocalCorrespondence.IsEps a ε) (D : LocalCorrespondence.Ms x) (Φ : x.W)
    (hnrm : ∀ s : ℂ, ∃ cs : WD x 1, cs.tr = LocalCorrespondence.LF.nrm s)
    {m1 m2 k l1 l2 : ℕ} (V1 : WD x m1) (V2 : WD x m2) (c : Fin k → WD x 1) (P : WD x k)
    (hP : (diagonalWeilDeligne c).Iso P) (T1 : WD x l1) (T2 : WD x l2) (h1 : V1.IsTensorProductWD P T1) (h2 : V2.IsTensorProductWD P T2)
    (hc : ∀ i s, (weilDeligneTwistByChar V1 (c i)).WeilDeligneLFactorInv Φ s = (weilDeligneTwistByChar V2 (c i)).WeilDeligneLFactorInv Φ s ∧
      (weilDeligneTwistByChar V1 (c i)).eps ε Φ D.ψ s = (weilDeligneTwistByChar V2 (c i)).eps ε Φ D.ψ s) (s : ℂ) :
    T1.WeilDeligneLFactorInv Φ s = T2.WeilDeligneLFactorInv Φ s ∧ T1.eps ε Φ D.ψ s = T2.eps ε Φ D.ψ s := by
  obtain ⟨L1, R1, t1⟩ := diag_L c hP h1 Φ s
  obtain ⟨L2, R2, t2⟩ := diag_L c hP h2 Φ s
  obtain ⟨cs, hcs⟩ := hnrm s
  have key : ∀ {mm ll : ℕ} (V : WD x mm) (T : WD x ll), T.tr = ∑ i, (weilDeligneTwistByChar V (c i)).tr →
      gR (fun w => T.ρ w) T.N Φ s = ∏ i, gR (fun w => (weilDeligneTwistByChar V (c i)).ρ w) (weilDeligneTwistByChar V (c i)).N Φ s →
      T.eps ε Φ D.ψ s = ∏ i, (weilDeligneTwistByChar V (c i)).eps ε Φ D.ψ s := by
    intro mm ll V T ht hR
    rw [eps_eq, ht, hR]
    have hs : (∑ i, (weilDeligneTwistByChar V (c i)).tr) * LocalCorrespondence.LF.nrm s = ∑ i, (weilDeligneTwistByChar (weilDeligneTwistByChar V (c i)) cs).tr := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [weilDeligneTwistByChar_tr, hcs]; ring
    rw [hs, (eps_sum hE D k _ (fun i => ⟨_, _, rfl⟩)).2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eps_eq, weilDeligneTwistByChar_tr, hcs, mul_comm (LocalCorrespondence.LF.nrm s) _, mul_comm]
  refine ⟨by rw [L1, L2]; exact Finset.prod_congr rfl fun i _ => (hc i s).1, ?_⟩
  rw [key V1 T1 t1 R1, key V2 T2 t2 R2]
  exact Finset.prod_congr rfl fun i _ => (hc i s).2
