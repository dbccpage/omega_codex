import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.RestrictedConnection

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel MvPowerSeries

theorem snorm_natAdd_le_mul_firstCoordinates {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (hW : W4Norm S) {L : LeafData S}
    {Y : leafFunctionData S L} (D : senModuleData S L Y) {Cm Cm' : Matrix (Fin D.R) (Fin D.R) S.PS}
    {N : leafBundle S L Y} {eqv : Fin N.B.n ≃ Fin (D.R + D.R)}
    (hRe : realizesInCoordinates D Cm Cm' N eqv) {n : ℕ} (hn : D.n1 ≤ n) {v : Fin N.B.n → S.Ainf}
    (hv : v ∈ subbundleTowerSections N n (N.B.e (Y.rho n))) (i : Fin D.R) :
    S.snorm (v (eqv.symm (Fin.natAdd D.R i))) ≤
      AbsoluteGrothendieck.SenModuleBundle.Bd.connectionBoundBeta D * vectorSpectralNorm S (firstCoordinates (S := S) eqv v) := by
  obtain ⟨-, -, he, -, -⟩ := hRe
  have hn0 : L.n0 ≤ n := D.n1_le.trans hn
  obtain ⟨hvA, hvfix⟩ := hv
  rw [he (Y.rho n) (Y.rho_mem n)] at hvfix
  set w : Fin (D.R + D.R) → S.Ainf := fun k => v (eqv.symm k) with hw
  have hwA : ∀ k, w k ∈ S.A n ⊤ := fun k => hvA _
  set M := vectorSpectralNorm S (firstCoordinates (S := S) eqv v) with hM
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun _ => snorm_nonneg S _
  have hleM : ∀ i : Fin D.R, S.snorm (w (Fin.castAdd D.R i)) ≤ M := fun i =>
    le_ciSup (f := fun i => S.snorm (v (eqv.symm (Fin.castAdd D.R i))))
      (Finite.bddAbove_range _) i
  have hrow : ∀ i : Fin D.R,
      (∑ l, Y.jt n (D.T i l) * w (Fin.castAdd D.R l)) + Y.jt n Y.sF * w (Fin.natAdd D.R i) =
        w (Fin.castAdd D.R i) := by
    intro i
    have h := congrFun hvfix (eqv.symm (Fin.castAdd D.R i))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply] at h
    rw [← Equiv.sum_comp eqv.symm] at h
    simp only [Equiv.apply_symm_apply] at h
    rw [Fin.sum_univ_add] at h
    simp only [senBlockIdempotent, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul] at h
    have h2 : ∑ l : Fin D.R, Y.jt n (Y.sF * (1 : Matrix (Fin D.R) (Fin D.R) S.PS) i l) *
        v (eqv.symm (Fin.natAdd D.R l)) = Y.jt n Y.sF * v (eqv.symm (Fin.natAdd D.R i)) := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.one_apply_eq, mul_one]
      · intro l _ hl
        rw [Matrix.one_apply_ne (Ne.symm hl), mul_zero, AbsoluteGrothendieck.SenModuleBundle.Bd.jt_map_zero₂ Y hn0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h2] at h
    exact h
  have hpn := AbsoluteGrothendieck.SenModuleBundle.Bd.prime_cast_pow_pos (p := p) n
  have hga := AbsoluteGrothendieck.SenModuleBundle.Bd.maxOnePowExponent_ge D
  have hbot : ∀ i : Fin D.R, S.snorm (w (Fin.natAdd D.R i)) ≤ AbsoluteGrothendieck.SenModuleBundle.Bd.connectionBoundBeta D * M := by
    intro i
    set φ : S.PS := C (((p : Cp) ^ n)⁻¹) * X 0 with hφ
    have hφm : φ ∈ S.PolydiscTateAlgebra ⊤ := mul_mem (C_mem_restricted_top S _) (AbsoluteGrothendieck.SenModuleBundle.Bd.X_zero_mem_OP_top₂ S)
    have hgφ : S.gauss φ = (p : ℝ) ^ n * ‖S.vr‖ := by
      rw [hφ, gauss_C_mul₂, AbsoluteGrothendieck.SenModuleBundle.Bd.gauss_X0, norm_inv, norm_pow, S.norm_p, inv_pow,
        inv_inv]
    have hTm : ∀ l, Y.jt n (D.T i l) ∈ S.A n ⊤ := fun l =>
      Y.levelRestriction_mem₂ n hn0 _ (D.T_mem _ (Y.rho_mem n) i l)
    have key : S.mono 0 φ * w (Fin.natAdd D.R i) =
        w (Fin.castAdd D.R i) - ∑ l, Y.jt n (D.T i l) * w (Fin.castAdd D.R l) := by
      rw [← Y.levelRestriction_leafCoord n hn0]
      exact eq_sub_of_add_eq' (hrow i)
    have hsum : S.snorm (∑ l, Y.jt n (D.T i l) * w (Fin.castAdd D.R l)) ≤
        ((p : ℝ) ^ n * AbsoluteGrothendieck.SenModuleBundle.Bd.maxOnePowExponent D) * M := by
      refine (hasRestrictedRepresentative_sum_and_snorm_le S _ _ (fun l _ => hasRep_of_mem S
        (mul_mem (hTm l) (hwA _)))
        (mul_nonneg (mul_nonneg hpn.le (zero_le_one.trans hga)) hM0) fun l _ => ?_).2
      refine (snorm_mul_le S (A_le_R0 S n (hTm l))
        (A_le_R0 S n (hwA _))).trans ?_
      have hT := D.T_bound n hn i l
      have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have hT' : S.snorm (Y.jt n (D.T i l)) ≤ (p : ℝ) ^ n * AbsoluteGrothendieck.SenModuleBundle.Bd.maxOnePowExponent D := by
        refine hT.trans ?_
        rw [Real.rpow_add hp, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hpn.le
      exact mul_le_mul hT' (hleM l) (snorm_nonneg S _)
        (mul_nonneg hpn.le (zero_le_one.trans hga))
    have hmi : S.snorm (w (Fin.castAdd D.R i)) ≤ ((p : ℝ) ^ n * AbsoluteGrothendieck.SenModuleBundle.Bd.maxOnePowExponent D) * M := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ n * AbsoluteGrothendieck.SenModuleBundle.Bd.maxOnePowExponent D :=
        one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)) hga
      calc S.snorm (w (Fin.castAdd D.R i)) ≤ M := hleM i
        _ = 1 * M := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hM0
    have hsm : (∑ l, Y.jt n (D.T i l) * w (Fin.castAdd D.R l)) ∈ S.A n ⊤ :=
      sum_mem fun l _ => mul_mem (hTm l) (hwA (Fin.castAdd D.R l))
    have hsub := AbsoluteGrothendieck.SenModuleBundle.Bd.snorm_sub S (hwA (Fin.castAdd D.R i)) hsm
    have hge := AbsoluteGrothendieck.SenModuleBundle.Bd.snorm_ge S hW hφm (A_le_R0 S n (hwA (Fin.natAdd D.R i)))
    rw [key, hgφ] at hge
    have h3 : (p : ℝ) ^ n * (S.snorm (w (Fin.natAdd D.R i)) * ‖S.vr‖) ≤
        (p : ℝ) ^ n * (AbsoluteGrothendieck.SenModuleBundle.Bd.maxOnePowExponent D * M) := by
      have := hge.trans (hsub.trans (max_le hmi hsum))
      linarith [this]
    have h4 := le_of_mul_le_mul_left h3 hpn
    rw [AbsoluteGrothendieck.SenModuleBundle.Bd.connectionBoundBeta, div_mul_eq_mul_div, le_div_iff₀ (AbsoluteGrothendieck.SenModuleBundle.Bd.norm_vr_pos (S := S))]
    exact h4
  exact hbot i

end AbsoluteGrothendieck.UniformSenBounds.Core
