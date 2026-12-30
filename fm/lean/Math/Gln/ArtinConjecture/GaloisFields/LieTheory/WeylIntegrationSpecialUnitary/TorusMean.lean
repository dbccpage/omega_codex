import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.HaarVanishing
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.ConstantTermVanishing
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open MeasureTheory Complex Matrix
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {n : ℕ}

theorem norm_expTwoPiIUnit (r : ℝ) : ‖((expTwoPiIUnit r : ℂˣ) : ℂ)‖ = 1 := by
  simp only [expTwoPiIUnit, Units.val_mk0]
  rw [show (2 * Real.pi * I * r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_specialTorusPoint_eq_one (θ : Fin (2 * n) → ℝ) (j : Fin (2 * n + 1)) : ‖((uu θ j : ℂˣ) : ℂ)‖ = 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [uu, Fin.snoc_last, norm_prod, norm_expTwoPiIUnit]
  · simp [uu, Fin.snoc_castSucc, norm_expTwoPiIUnit]

theorem star_of_norm (z : ℂ) (h : ‖z‖ = 1) : star z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem star_uu_eq_inv (θ : Fin (2 * n) → ℝ) (j : Fin (2 * n + 1)) : star ((uu θ j : ℂˣ) : ℂ) = ((uu θ j)⁻¹ : ℂˣ) := by
  rw [star_of_norm _ (norm_specialTorusPoint_eq_one θ j), Units.val_inv_eq_inv_val]

theorem matrix_mkG_diagonal_specialTorusPoint (θ : Fin (2 * n) → ℝ) :
    gm (ArtinGalois.PW.mkG n True (diagonal fun j => (uu θ j : ℂ))) = diagonal fun j => (uu θ j : ℂ) := by
  have hU : (diagonal fun j => (uu θ j : ℂ)) ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [show (fun j => (uu θ j : ℂ) * (star (fun j => (uu θ j : ℂ))) j) = fun _ => 1 by
      ext j; simp only [Pi.star_apply, star_uu_eq_inv]; simp]
    rfl
  have hG : (⟨_, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n True := by
    simp only [ArtinGalois.AW.grp, Subgroup.mem_mk, Set.mem_setOf_eq, if_true]
    show (diagonal fun j => (uu θ j : ℂ)).det = 1
    rw [Matrix.det_diagonal, ← Units.coe_prod, prod_uu_eq_one, Units.val_one]
  have h : ∃ hU : (diagonal fun j => (uu θ j : ℂ)) ∈ ArtinGalois.AW.OddUnitaryGroup n, (⟨_, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n True := ⟨hU, hG⟩
  rw [ArtinGalois.PW.mkG, dif_pos h]; rfl

theorem tracePower_diagonal_specialTorusPoint (θ : Fin (2 * n) → ℝ) (k : ℤ) :
    tracePower (diagonal fun j => (uu θ j : ℂ)) k = ∑ j, ((uu θ j ^ k : ℂˣ) : ℂ) := by
  unfold tracePower hm; split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    subst hm
    rw [show (- -(m : ℤ)).toNat = m by omega, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_pow, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.pow_apply, Pi.star_apply, star_uu_eq_inv, Units.val_inv_eq_inv_val, inv_pow]
    rw [Units.val_zpow_eq_zpow_val, _root_.zpow_neg, zpow_natCast]

theorem ev_torus (θ : Fin (2 * n) → ℝ) (Q : TracePolynomial) :
    evM (gm (ArtinGalois.PW.mkG n True (diagonal fun j => (uu θ j : ℂ)))) Q = evalL (uu θ) (evT _ Q) := by
  rw [matrix_mkG_diagonal_specialTorusPoint]; exact eval_tracePolynomial_eq_evalL_of_tracePower_eq _ _ (tracePower_diagonal_specialTorusPoint θ) Q

theorem evalL_laurentVandermonde_eq_det {N : ℕ} (u : Fin N → ℂˣ) : evalL u (LaurentVandermonde N) = (vandermonde fun i => (u i : ℂ)).det := by
  rw [Av_eq_det_vandermonde]
  have := RingHom.map_det (evalL u).toRingHom (vandermonde fun i : Fin N => TorusCoordinatePower i 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, vandermonde_apply, map_pow, TorusCoordinatePower]
  change (evalL u) (mo (Pi.single i 1)) ^ (j : ℕ) = _
  rw [evalL_laurentMonomial]; congr 1
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp

theorem norm_altA_zero_eq_norm_det_vandermonde (t : Fin (2 * n + 1) → ℂ) :
    ‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t‖ = ‖(vandermonde t).det‖ := by
  have hM : (of fun i j => t j ^ ((0 : Fin (2 * n + 1) → ℤ) i + ((2 * n + 1 : ℕ) : ℤ) - 1 - (i : ℕ))) =
      ((vandermonde t).submatrix id Fin.revPerm).transpose := by
    ext i j
    simp only [of_apply, transpose_apply, submatrix_apply, id, vandermonde_apply, Fin.revPerm_apply, Fin.val_rev,
      Pi.zero_apply, zero_add]
    rw [show ((2 * n + 1 : ℕ) : ℤ) - 1 - (i : ℕ) = ((2 * n + 1 - (i + 1) : ℕ) : ℤ) by
      have := i.isLt; omega, zpow_natCast]
  unfold ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL
  rw [hM, det_transpose, det_permute', norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * n + 1)))) with h | h <;> simp [h]

theorem torusMean_bridge (Q : TracePolynomial) :
    ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x => evM (gm (ArtinGalois.PW.mkG n True (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x)))) Q *
      ((‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x)‖ ^ 2 : ℝ) : ℂ)) =
      SpecialTorusConstantTerm (n := n) (evT (2 * n + 1) Q * (LaurentVandermonde (2 * n + 1) * iota (2 * n + 1) (LaurentVandermonde (2 * n + 1)))) := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.torusMean
  rw [← torusMean_evalL]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun θ _ => ?_
  simp only
  rw [← specialTorusPoint_val_eq_snocInvProd θ, ev_torus, norm_altA_zero_eq_norm_det_vandermonde, ← evalL_laurentVandermonde_eq_det, map_mul, map_mul, ← star_evalL_laurentVandermonde _ (star_uu_eq_inv θ)]
  congr 1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
