import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.IntegrandContinuity
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section integ2
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable {Q : QS G} {n : ℕ} {t : GL (Fin (2 * n + 1)) Q.x.K} {c : ℂ} {ω : Q.x.Kˣ →* ℂˣ}

def EntryNormSum (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) : ℝ := ∑ i, ∑ j, ‖A i j‖

theorem norm_entry_le_Esum (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) (i j : Fin (2 * n + 1)) :
    ‖A i j‖ ≤ EntryNormSum A :=
  (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem entry3 (A B C : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (i j : Fin (2 * n + 1)) : ‖(A * B * C) i j‖ ≤ EntryNormSum A * EntryNormSum C := by
  rw [Matrix.mul_apply]
  calc ‖∑ l, (A * B) i l * C l j‖ ≤ ∑ l, ‖(A * B) i l‖ * ‖C l j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (norm_mul _ _).le)
    _ ≤ ∑ l, EntryNormSum A * ‖C l j‖ := Finset.sum_le_sum fun l _ => by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun k _ => ?_).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hB k l)
    _ = EntryNormSum A * ∑ l, ‖C l j‖ := by rw [Finset.mul_sum]
    _ ≤ EntryNormSum A * EntryNormSum C := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        calc ∑ l, ‖C l j‖ = ∑ l, ‖C l j‖ := rfl
          _ ≤ ∑ l, ∑ j', ‖C l j'‖ := Finset.sum_le_sum fun l _ =>
              Finset.single_le_sum (f := fun j' => ‖C l j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

theorem supp_bound (hω : IsUnramifiedLocalCharacter ω) (g₁ g₂ : Q.x.G (2 * n + 1)) : ∃ R : ℝ, ∀ b : QL.Tri (2 * n + 1) → Q.x.K,
    conjugateMaximalCompactTestFunction Q n t c ω ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) ≠ 0 → ∀ p, ‖b p‖ ≤ R := by
  set Δ : ℝ := ‖(g₂.val).det‖ * ‖((g₁⁻¹).val).det‖
  have hΔ : 0 < Δ := mul_pos (norm_pos_iff.2 (Matrix.isUnits_det_units g₂).ne_zero)
    (norm_pos_iff.2 (Matrix.isUnits_det_units g₁⁻¹).ne_zero)
  refine ⟨max 1 Δ⁻¹ * (EntryNormSum (g₂ * t).val * EntryNormSum (t⁻¹ * g₁⁻¹).val), fun b hb p => ?_⟩
  obtain ⟨z, hz⟩ := exists_congruent_of_basicFunction_ne_zero hb
  obtain ⟨κ, hκ, eκ⟩ := exists_mem_KO_val_eq_of_CongO_zero hz
  set U := Q.uT b
  have hU1 : U.det = 1 := ArtinGaloisProofs.TwistedLocalTestFunctions.det_unitriangular_splitPlace Q b
  set V : GL (Fin (2 * n + 1)) Q.x.K := g₁ * t * κ * t⁻¹ * g₂⁻¹
  have hUinv : U⁻¹ = (z : Q.x.K) • V.val := by
    have e1 : κ.val = (z : Q.x.K)⁻¹ • ((t⁻¹).val * ((g₁.val)⁻¹ * U⁻¹ * g₂.val) * t.val) := eκ
    have e2 : V.val = (g₁ * t).val * κ.val * (t⁻¹ * g₂⁻¹).val := by simp only [V, Units.val_mul, Matrix.mul_assoc]
    rw [e2, e1, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ z.ne_zero, one_smul]
    simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.mul_assoc]
    have h1 : ∀ (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K), g₁.val * (t.val * (t.val⁻¹ * ((g₁.val)⁻¹ * A))) = A := by
      intro A
      rw [← Matrix.mul_assoc t.val, Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units t), Matrix.one_mul,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units g₁), Matrix.one_mul]
    have h2 : g₂.val * (t.val * (t.val⁻¹ * (g₂.val)⁻¹)) = 1 := by
      rw [← Matrix.mul_assoc t.val, Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units t), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units g₂)]
    rw [h1, h2, Matrix.mul_one]
  have hU : U = (z : Q.x.K)⁻¹ • (V⁻¹).val := by
    have : U = (U⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv U (by rw [hU1]; exact isUnit_one)).symm
    rw [this, hUinv, ArtinGaloisProofs.TwistedLocalTestFunctions.inv_smul_u, Matrix.coe_units_inv]
  have hExp_neg_tsum_add_half_pairing : (V⁻¹).val = (g₂ * t).val * (κ⁻¹).val * (t⁻¹ * g₁⁻¹).val := by
    have : V⁻¹ = (g₂ * t) * κ⁻¹ * (t⁻¹ * g₁⁻¹) := by simp only [V]; group
    rw [this, Units.val_mul, Units.val_mul]
  have hdetV : ‖((V⁻¹).val).det‖ = Δ := by
    have hk := (congruent_zero_of_mem_integralGL (x := Q.x) (inv_mem hκ)).2.1
    have ht : ‖(t.val).det‖ * ‖((t⁻¹).val).det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
    rw [hExp_neg_tsum_add_half_pairing]; simp only [Units.val_mul, Matrix.det_mul, norm_mul]
    rw [hk]; simp only [Δ]; linear_combination (‖(g₂.val).det‖ * ‖((g₁⁻¹).val).det‖) * ht
  have hz : ‖((z : Q.x.K))⁻¹‖ ^ (2 * n + 1) * Δ = 1 := by
    have := congrArg norm hU1
    rw [hU, Matrix.det_smul, norm_mul, norm_pow, Fintype.card_fin, hdetV, norm_one] at this
    exact this
  have hzle : ‖((z : Q.x.K))⁻¹‖ ≤ max 1 Δ⁻¹ := by
    by_cases h : ‖((z : Q.x.K))⁻¹‖ ≤ 1
    · exact h.trans (le_max_left _ _)
    · push_neg at h
      refine le_trans ?_ (le_max_right _ _)
      have : ‖((z : Q.x.K))⁻¹‖ ≤ ‖((z : Q.x.K))⁻¹‖ ^ (2 * n + 1) := le_self_pow₀ h.le (by omega)
      exact this.trans_eq (eq_inv_of_mul_eq_one_left hz)
  have hbp : b p = U p.1.1 p.1.2 := by
    simp only [U, QS.uT, Matrix.of_apply, if_neg (ne_of_lt p.2), dif_pos p.2]
  rw [hbp, hU, Matrix.smul_apply, smul_eq_mul, norm_mul, hExp_neg_tsum_add_half_pairing]
  exact mul_le_mul hzle (entry3 _ _ _ (congruent_zero_of_mem_integralGL (x := Q.x) (inv_mem hκ)).1 _ _) (norm_nonneg _)
    (le_trans zero_le_one (le_max_left _ _))

theorem integrand_int (hω : IsUnramifiedLocalCharacter ω) (ht : t.val.IsDiag) (g₁ g₂ : Q.x.G (2 * n + 1)) :
    Integrable (fun b : QL.Tri (2 * n + 1) → Q.x.K =>
      conjugateMaximalCompactTestFunction Q n t c ω ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) * (starRingEnd ℂ) (Q.splitUnipotentCharacter b))
      (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  haveI : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  haveI : IsFiniteMeasureOnCompacts Q.splitQuotientMeasure := IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  haveI : SigmaFinite Q.splitQuotientMeasure := SMul.sigmaFinite (μ := Q.D.dx) (Real.toNNReal _)
  obtain ⟨R, hR⟩ := supp_bound (t := t) (c := c) hω g₁ g₂
  have hcont : Continuous fun b : QL.Tri (2 * n + 1) → Q.x.K =>
      conjugateMaximalCompactTestFunction Q n t c ω ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) * (starRingEnd ℂ) (Q.splitUnipotentCharacter b) := by
    refine (cont_integrand hω ht g₁ g₂).mul (Complex.continuous_conj.comp ?_)
    unfold QS.splitUnipotentCharacter
    exact continuous_subtype_val.comp (Q.D.cont.comp (continuous_finsetSum _ fun p _ => by
      split_ifs
      · exact continuous_apply p
      · exact continuous_const))
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := Set.pi Set.univ fun _ => Metric.closedBall (0 : Q.x.K) R)
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _) fun b hb => ?_
  by_contra h0
  apply hb
  intro p _
  simpa [Metric.mem_closedBall, dist_zero_right] using hR b (left_ne_zero_of_mul h0) p
end integ2
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
