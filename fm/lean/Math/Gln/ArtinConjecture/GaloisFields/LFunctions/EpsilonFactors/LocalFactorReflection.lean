import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.Nonvanishing
set_option autoImplicit false
open Polynomial LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.expB
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_polynomial_natDegree_le_Linv_eq (V : WD x n) (Φ : x.W) : ∃ P : ℂ[X], P.coeff 0 = 1 ∧ P.natDegree ≤ n ∧
    ∀ s, V.WeilDeligneLFactorInv Φ s = P.eval ((x.q : ℂ) ^ (-s)) := by
  have hst : ∀ u ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin u ∈ V.inertiaInvariantsKerMonodromy := mulVec_mem_invN₂ V Φ
  let T : V.inertiaInvariantsKerMonodromy →ₗ[ℂ] V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict hst
  let b := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  let M := LinearMap.toMatrix b b T
  refine ⟨M.charpolyRev, by rw [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev], ?_, fun s => ?_⟩
  · rw [← Matrix.reverse_charpoly]
    refine M.charpoly.reverse_natDegree_le.trans ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact (Submodule.finrank_le _).trans (by simp)
  · have hL : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := by
      intro a ha
      simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (mulVec_mem_invN₂ V Φ a ha))
    rw [WD.WeilDeligneLFactorInv, detOn, dif_pos hL, ← LinearMap.det_toMatrix b]
    have e : (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hL = 1 - (x.q : ℂ) ^ (-s) • T :=
      LinearMap.ext fun a => Subtype.ext (by
        simp [T])
    rw [e, map_sub (LinearMap.toMatrix b b) (1 : Module.End ℂ V.inertiaInvariantsKerMonodromy) ((x.q : ℂ) ^ (-s) • T), map_smul,
      LinearMap.toMatrix_one, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a c
    simp [M, Matrix.one_apply, apply_ite]
    ring

theorem dual_poly (x : LocalCorrespondence.LF) (Q : ℂ[X]) (N : ℕ) (hQ : Q.natDegree ≤ N) (h0 : Q.coeff 0 = 1) :
    ∃ R : ℂ[X], R.coeff N = 1 ∧ ∀ s : ℂ,
      Q.eval ((x.q : ℂ) ^ (-(1 - s))) = R.eval ((x.q : ℂ) ^ (-s)) * ((x.q : ℂ) ^ (-s))⁻¹ ^ N := by
  set Q1 := Q.comp (C (x.q : ℂ)⁻¹ * X) with hQ1
  have hd : Q1.natDegree ≤ N := by
    refine natDegree_comp_le.trans ?_
    have : (C (x.q : ℂ)⁻¹ * X).natDegree ≤ 1 := natDegree_C_mul_le _ _ |>.trans natDegree_X_le
    calc Q.natDegree * (C (x.q : ℂ)⁻¹ * X).natDegree ≤ N * 1 := Nat.mul_le_mul hQ this
      _ = N := mul_one N
  refine ⟨reflect N Q1, ?_, fun s => ?_⟩
  · rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, hQ1, eval_comp]
    simp [← coeff_zero_eq_eval_zero, h0]
  · set t := (x.q : ℂ) ^ (-s) with ht
    have htn : t ≠ 0 := by
      rw [ht, Complex.cpow_def_of_ne_zero (q_ne x)]; exact Complex.exp_ne_zero _
    letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero htn)
    have key := eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ N Q1 hd
    rw [invOf_eq_inv, inv_inv] at key
    have e1 : (x.q : ℂ) ^ (-(1 - s)) = (x.q : ℂ)⁻¹ * t⁻¹ := by
      rw [show -(1 - s) = (-1 : ℂ) + s by ring, Complex.cpow_add _ _ (q_ne x), Complex.cpow_neg_one, ht,
        Complex.cpow_neg, inv_inv]
    rw [e1]
    change eval t (reflect N Q1) * t⁻¹ ^ N = eval t⁻¹ Q1 at key
    rw [key, hQ1, eval_comp]
    simp

theorem natTrailingDegree_C_mul_X_pow_mul_bounds (b : ℂ) (hb : b ≠ 0) (a N : ℕ) (P R : ℂ[X]) (hP : P.coeff 0 = 1) (hR : R.coeff N = 1) :
    C b * X ^ a * P * R ≠ 0 ∧ a ≤ (C b * X ^ a * P * R).natTrailingDegree ∧
      (C b * X ^ a * P * R).natTrailingDegree ≤ a + N := by
  have hC : (C b : ℂ[X]) ≠ 0 := C_ne_zero.2 hb
  have hX : (X ^ a : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have hR0 : R ≠ 0 := fun h => by simp [h] at hR
  have hCX : C b * X ^ a ≠ 0 := mul_ne_zero hC hX
  have hCXP : C b * X ^ a * P ≠ 0 := mul_ne_zero hCX hP0
  have e : (C b * X ^ a * P * R).natTrailingDegree = a + R.natTrailingDegree := by
    rw [natTrailingDegree_mul hCXP hR0, natTrailingDegree_mul hCX hP0, natTrailingDegree_mul hC hX,
      natTrailingDegree_C, natTrailingDegree_X_pow,
      natTrailingDegree_eq_zero.2 (Or.inr (by rw [hP]; exact one_ne_zero))]
    ring
  have hk : R.natTrailingDegree ≤ N := natTrailingDegree_le_of_ne_zero (by rw [hR]; exact one_ne_zero)
  refine ⟨mul_ne_zero hCXP hR0, ?_, ?_⟩ <;> omega

theorem key (N aU aV : ℕ) (bU bV : ℂ) (hbU : bU ≠ 0) (hbV : bV ≠ 0) (P1 P2 R1 R2 : ℂ[X])
    (h1 : P1.coeff 0 = 1) (h2 : P2.coeff 0 = 1) (hR1 : R1.coeff N = 1) (hR2 : R2.coeff N = 1)
    (h : ∀ t : ℂ, t ≠ 0 → bU * t ^ aU * P1.eval t * R1.eval t = bV * t ^ aV * P2.eval t * R2.eval t) :
    ((aU : ℤ) - aV).natAbs ≤ N := by
  have e : C bU * X ^ aU * P1 * R1 = C bV * X ^ aV * P2 * R2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ ((Set.finite_singleton (0 : ℂ)).infinite_compl))
    intro t ht
    simpa using h t ht
  obtain ⟨-, a1, a2⟩ := natTrailingDegree_C_mul_X_pow_mul_bounds bU hbU aU N P1 R1 h1 hR1
  obtain ⟨-, b1, b2⟩ := natTrailingDegree_C_mul_X_pow_mul_bounds bV hbV aV N P2 R2 h2 hR2
  rw [e] at a1 a2
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  constructor <;> omega

end ArtinGaloisProofs.expB
