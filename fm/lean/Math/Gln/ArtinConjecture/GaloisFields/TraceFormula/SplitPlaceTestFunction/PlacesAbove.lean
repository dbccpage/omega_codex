import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceTestFunction.NormOneIdele
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sx
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitSupportComparison
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem cpt_dia_mul_val_apply {N : ℕ} (u : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) (a b : Fin N) :
    (ArtinGalois.AutomorphicAnalyticInputs.cpt u (RamanujanSelberg.blockScalarDiagonal N z * s)).val a b = z.val.2 u * (ArtinGalois.AutomorphicAnalyticInputs.cpt u s).val a b := by
  rw [map_mul, Units.val_mul, cpt_val u (RamanujanSelberg.blockScalarDiagonal N z), ArtinGaloisProofs.F8B_cen.val_scalarGL, Matrix.diagonal_map (map_zero _),
    Matrix.diagonal_mul]
  rfl

theorem supp (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (w : RamanujanSelberg.Pl k) (hsp : conjOf w ≠ w) {N : ℕ} (s : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s)
    (z0 : (w.adicCompletion k)ˣ) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ (∀ u, u ≠ w → u ≠ conjOf w → z.val.2 u = 1) ∧ z.val.1 = 1 ∧
      (∀ a b, (ArtinGalois.AutomorphicAnalyticInputs.cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val a b = ((z0 : w.adicCompletion k) • (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val) a b) ∧
      (∀ a b, ‖(ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf w) (RamanujanSelberg.blockScalarDiagonal N z * s)).val a b‖ =
        ‖((z0 : w.adicCompletion k)⁻¹ • (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val⁻¹) a b‖) := by
  obtain ⟨z, h1, h2, h3, h4, h5⟩ := exists_unitary_idele_at_split_place g.c g.hc w hsp z0
  refine ⟨z, h1, h2, h3, fun a b => ?_, fun a b => ?_⟩
  · rw [cpt_dia_mul_val_apply, h4]; rfl
  · rw [cpt_dia_mul_val_apply, norm_mul, h5, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_component_conjOf_eq_norm_inv_entry g.c g.hc hs w a b]

theorem bound_mul (u : RamanujanSelberg.Pl k) {q : ℕ} (hq : Ideal.absNorm u.asIdeal = q) (a : ℕ) (e : u.adicCompletion k)
    (he : ‖e‖ ≤ (q : ℝ) ^ a) : Valued.v (((q ^ a : ℕ) : u.adicCompletion k) * e) ≤ 1 := by
  rw [v_le_one_iff, norm_mul]
  have hq1 : (0 : ℝ) < q := by
    rw [← hq]; exact_mod_cast (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm u))
  have h1 := norm_natCast_pow_le_of_absNorm_eq u hq a
  calc ‖((q ^ a : ℕ) : u.adicCompletion k)‖ * ‖e‖ ≤ (q : ℝ) ^ (-(a : ℤ)) * (q : ℝ) ^ a :=
        mul_le_mul h1 he (norm_nonneg _) (zpow_nonneg hq1.le _)
    _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq1 a).ne']

theorem lm_norm_le {w : RamanujanSelberg.Pl k} {N : ℕ} (M : Matrix (Fin N) (Fin N) (w.adicCompletion k)) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (r : ℕ) (h : r ≤ N) : ‖ArtinGalois.KA.lowMinor M r h‖ ≤ 1 :=
  det_norm_le _ (fun _ _ => hM _ _)

theorem mem_above {v : (places k).V} {w : RamanujanSelberg.Pl k} (h : w ∈ above v) : w = v.1 ∨ w = conjOf v.1 := by
  unfold above at h
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_singleton.1 h)

theorem not_above {v : (places k).V} {w : RamanujanSelberg.Pl k} (h : w ∉ above v) : w ≠ v.1 ∧ w ≠ conjOf v.1 := by
  unfold above at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact h
end ArtinGaloisProofs.SplitSupportComparison
