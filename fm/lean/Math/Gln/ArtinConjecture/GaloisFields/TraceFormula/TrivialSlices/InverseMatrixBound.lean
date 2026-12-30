import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.LocalIdele
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Vs
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem glue (hC : ConjStd) (G : Finset (places k).V) (zs : (places k).V → (RamanujanSelberg.Ad k)ˣ)
    (hzs : ∀ v ∈ G, (zs v).val * g.c (zs v).val = 1) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
      ∀ v : (places k).V, ‖pw v.1 z.val‖ = if v ∈ G then ‖pw v.1 (zs v).val‖ else 1 := by
  let a : ∀ v : (places k).V, (v.1.adicCompletion k)ˣ := fun v => Units.mk0 (pw v.1 (zs v).val) (pw_units_val_ne_zero _ _)
  let Gs := G.filter fun v => (places k).split v
  refine ⟨∏ v ∈ Gs, localIdeleDivConj g v.1 (a v), conj_of_mul g _ ?_, fun v' => ?_⟩
  · rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => normOneIdele_mul_conj g hC v.1 (a v)
  · have hpw : pw v'.1 (∏ v ∈ Gs, localIdeleDivConj g v.1 (a v)).val = ∏ v ∈ Gs, pw v'.1 (localIdeleDivConj g v.1 (a v)).val := by
      rw [Units.coe_prod, map_prod]
    rw [hpw, norm_prod]
    have hfac : ∀ v ∈ Gs, v ≠ v' → ‖pw v'.1 (localIdeleDivConj g v.1 (a v)).val‖ = 1 := by
      intro v hv hne
      rw [norm_localComponent_normOneIdele g hC, pw_locU_of_ne (fun h => hne (Subtype.ext h.symm)), pw_locU_of_ne (conjOf_ne_chosen v v' hne)]
      simp
    by_cases hG : v' ∈ Gs
    · rw [Finset.prod_eq_single v' hfac (fun h => absurd hG h)]
      have hsp : (places k).split v' := (Finset.mem_filter.1 hG).2
      rw [norm_localComponent_normOneIdele g hC, pw_locU_self, pw_locU_of_ne (show conjOf v'.1 ≠ v'.1 from hsp), norm_one, div_one,
        if_pos (Finset.mem_filter.1 hG).1]
      rfl
    · rw [Finset.prod_eq_one (fun v hv => hfac v hv (fun h => hG (h ▸ hv)))]
      split_ifs with hv
      · have hin : ¬ (places k).split v' := fun h => hG (Finset.mem_filter.2 ⟨hv, h⟩)
        have hn := norm_z g hC (zs v') (hzs v' hv) v'.1
        rw [conj_inert v' hin] at hn
        have h0 := norm_nonneg (pw v'.1 (zs v').val)
        nlinarith [sq_nonneg (‖pw v'.1 (zs v').val‖ - 1)]
      · rfl

end Vs

section Mb
variable {K : Type} [NormedField K] {N : ℕ}

theorem row_le (A : Matrix (Fin N) (Fin N) K) (i : Fin N) : ∑ a, ‖A i a‖ ≤ ∑ a, ∑ b, ‖A a b‖ :=
  Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

theorem col_le (A : Matrix (Fin N) (Fin N) K) (j : Fin N) : ∑ b, ‖A b j‖ ≤ ∑ a, ∑ b, ‖A a b‖ :=
  Finset.sum_le_sum fun b _ => Finset.single_le_sum (f := fun c => ‖A b c‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)

theorem norm_mul_mul_apply_le₄ (A B C : Matrix (Fin N) (Fin N) K) (hB : ∀ a b, ‖B a b‖ ≤ 1) (i j : Fin N) :
    ‖(A * B * C) i j‖ ≤ (∑ a, ∑ b, ‖A a b‖) * (∑ a, ∑ b, ‖C a b‖) := by
  have hAB : ∀ b, ‖(A * B) i b‖ ≤ ∑ a, ‖A i a‖ := by
    intro b
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hB a b)
  rw [Matrix.mul_apply]
  calc ‖∑ b, (A * B) i b * C b j‖ ≤ ∑ b, ‖(A * B) i b‖ * ‖C b j‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
    _ ≤ ∑ b, (∑ a, ‖A i a‖) * ‖C b j‖ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hAB b) (norm_nonneg _)
    _ = (∑ a, ‖A i a‖) * ∑ b, ‖C b j‖ := by rw [Finset.mul_sum]
    _ ≤ (∑ a, ∑ b, ‖A a b‖) * (∑ a, ∑ b, ‖C a b‖) :=
        mul_le_mul (row_le A i) (col_le C j) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem cpt_bound {C : Set (Matrix (Fin N) (Fin N) K)} (hC : IsCompact C) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ M ∈ C, ∀ a b, ‖M a b‖ ≤ R := by
  have hc : Continuous fun M : Matrix (Fin N) (Fin N) K => ∑ a, ∑ b, ‖M a b‖ :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (continuous_id.matrix_elem a b).norm
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max R 1, le_max_right _ _, fun M hM a b => ?_⟩
  have h1 := hR M hM
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖M a b‖ ≤ ∑ a, ∑ b, ‖M a b‖ :=
    (Finset.single_le_sum (f := fun c => ‖M a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans (row_le M a)
  exact h2.trans ((le_abs_self _).trans (h1.trans (le_max_left _ _)))

theorem det_lower {C : Set (Matrix (Fin N) (Fin N) K)} (hC : IsCompact C) (hu : ∀ M ∈ C, IsUnit M.det) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M ∈ C, δ ≤ ‖M.det‖ := by
  by_cases hne : C.Nonempty
  · obtain ⟨M₀, hM₀, hmin⟩ := hC.exists_isMinOn hne (f := fun M => ‖M.det‖) (continuous_id.matrix_det.norm).continuousOn
    exact ⟨‖M₀.det‖, norm_pos_iff.2 (hu M₀ hM₀).ne_zero, fun M hM => hmin hM⟩
  · exact ⟨1, one_pos, fun M hM => absurd ⟨M, hM⟩ hne⟩

theorem det_bound (X : Matrix (Fin N) (Fin N) K) (R : ℝ) (h0 : 0 ≤ R) (hR : ∀ a b, ‖X a b‖ ≤ R) :
    ‖X.det‖ ≤ N.factorial * R ^ N := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ i, X (σ i) i‖ ≤ R ^ N := by
    intro σ
    have hs : ‖Equiv.Perm.sign σ • ∏ i, X (σ i) i‖ = ‖∏ i, X (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
      · rw [one_smul]
      · rw [Units.neg_smul, one_smul, norm_neg]
    rw [hs, norm_prod]
    calc ∏ i, ‖X (σ i) i‖ ≤ ∏ _i : Fin N, R := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hR _ _
      _ = R ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ i, X (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin N), R ^ N :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = N.factorial * R ^ N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem inv_bound (M : Matrix (Fin N) (Fin N) K) (R δ : ℝ) (h1 : 1 ≤ R) (hR : ∀ a b, ‖M a b‖ ≤ R) (hδ : 0 < δ)
    (hd : δ ≤ ‖M.det‖) (a b : Fin N) : ‖M⁻¹ a b‖ ≤ N.factorial * R ^ N / δ := by
  have hd0 : M.det ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hδ hd)
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv,
    Matrix.adjugate_apply]
  have hu : ‖(M.updateRow b (Pi.single a 1)).det‖ ≤ N.factorial * R ^ N := by
    refine det_bound _ R (zero_le_one.trans h1) fun c d => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp <;> linarith
    · exact hR c d
  rw [div_eq_inv_mul]
  have hpos : 0 ≤ (N.factorial : ℝ) * R ^ N := by positivity
  calc ‖M.det‖⁻¹ * ‖(M.updateRow b (Pi.single a 1)).det‖ ≤ δ⁻¹ * (N.factorial * R ^ N) :=
        mul_le_mul (inv_anti₀ hδ hd) hu (norm_nonneg _) (inv_nonneg.2 hδ.le)
    _ = δ⁻¹ * (N.factorial * R ^ N) := rfl

end Mb
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
