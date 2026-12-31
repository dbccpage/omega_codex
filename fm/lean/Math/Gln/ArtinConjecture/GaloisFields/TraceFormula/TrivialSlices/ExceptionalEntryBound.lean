import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.GenericEntryBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Ys
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem det_bar_norm (hC : ConjStd) {N : ℕ} (w : RamanujanSelberg.Pl k) (s : RamanujanSelberg.G k N) :
    ‖(cpt w (g.bar s)).val.det‖ = ‖(cpt (conjOf w) s).val.det‖ := by
  have h1 : (cpt w (g.bar s)).val.det = pw w (g.c s.val.det) := by
    rw [cpt_val, show ((g.bar s).val.map (pw w)).det = pw w (g.bar s).val.det from ((pw w).map_det _).symm]
    rw [show (g.bar s).val.det = g.c s.val.det from (g.c.toRingHom.map_det s.val).symm]
  have h2 : (cpt (conjOf w) s).val.det = pw (conjOf w) s.val.det := by
    rw [cpt_val]; exact ((pw (conjOf w)).map_det s.val).symm
  rw [h1, h2, norm_pw_c_eq_norm_pw_conjOf g hC]

theorem bar_eq_inv {N : ℕ} (s : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) : g.bar s = s⁻¹ :=
  eq_inv_of_mul_eq_one_right hs

theorem bound_B_split (hC : ConjStd) {N : ℕ} (v : (places k).V) (hsp : (places k).split v)
    (Φ : Matrix (Fin N) (Fin N) (g.Qs v hsp).x.K → ℂ)
    (hc : ∃ C : Set (Matrix (Fin N) (Fin N) (g.Qs v hsp).x.K), IsCompact C ∧ (∀ s ∈ C, IsUnit s.det) ∧
      ∀ s, Φ s ≠ 0 → IsUnit s.det ∧ ∃ z : (g.Qs v hsp).x.Kˣ, (z : (g.Qs v hsp).x.K) • s ∈ C) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → Φ (cpt (g.Qs v hsp).w s).val ≠ 0 →
      ∃ z₀ : (RamanujanSelberg.Ad k)ˣ, z₀.val * g.c z₀.val = 1 ∧
      ∀ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 → ‖pw (g.Qs v hsp).w z.val‖ = ‖pw (g.Qs v hsp).w z₀.val‖ →
        ∀ w, (w = (g.Qs v hsp).w ∨ w = conjOf (g.Qs v hsp).w) → ∀ a b, ‖(cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val a b‖ ≤ R := by
  obtain ⟨C, hCc, hCu, hCs⟩ := hc
  obtain ⟨RC, hRC1, hRC⟩ := cpt_bound (K := (g.Qs v hsp).w.adicCompletion k) hCc
  obtain ⟨δ, hδ, hδC⟩ := det_lower (K := (g.Qs v hsp).w.adicCompletion k) hCc hCu
  have hne0 : conjOf (g.Qs v hsp).w ≠ (g.Qs v hsp).w := by rw [(g.hs v hsp).1]; exact hsp
  refine ⟨max RC (N.factorial * RC ^ N / δ), le_max_of_le_left hRC1, fun s hs hΦ => ?_⟩
  obtain ⟨-, ζ, hζ⟩ := hCs _ hΦ
  refine ⟨localIdeleDivConj g (g.Qs v hsp).w ζ, conj_of_mul g _ (normOneIdele_mul_conj g hC _ ζ), fun z hz hzn w hw a b => ?_⟩
  have hz0 : ‖pw (g.Qs v hsp).w (localIdeleDivConj g (g.Qs v hsp).w ζ).val‖ = ‖(ζ : (g.Qs v hsp).w.adicCompletion k)‖ := by
    rw [norm_localComponent_normOneIdele g hC, pw_locU_self, pw_locU_of_ne hne0]; simp
  rw [hz0] at hzn
  have hζs : ∀ a b, ‖(ζ : (g.Qs v hsp).w.adicCompletion k)‖ * ‖(cpt (g.Qs v hsp).w s).val a b‖ ≤ RC := by
    intro a b
    have := hRC _ hζ a b
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul] at this
    exact this
  rcases hw with rfl | rfl
  · rw [component_scalar_mul₂, Matrix.smul_apply, smul_eq_mul, norm_mul, hzn]
    exact (hζs a b).trans (le_max_left _ _)
  · set w₀ := (g.Qs v hsp).w with hw₀
    set wb := conjOf w₀ with hwb
    have hzb : ‖pw wb z.val‖ = ‖(ζ : w₀.adicCompletion k)‖⁻¹ := by
      have := norm_z g hC z hz w₀
      rw [hzn] at this
      exact eq_inv_of_mul_eq_one_right this
    have hζ0 : ‖(ζ : w₀.adicCompletion k)‖ ≠ 0 := norm_ne_zero_iff.2 ζ.ne_zero
    set B := (cpt wb (g.bar s)).val with hB
    have hsb : (cpt wb s).val = B⁻¹ := by
      rw [hB, bar_eq_inv g s hs, map_inv, Matrix.coe_units_inv, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_GL _)]
    set zb := pw wb z.val with hzbd
    have hzb0 : zb ≠ 0 := pw_units_val_ne_zero wb z
    set M' := zb⁻¹ • B with hM'
    have hinv : M'⁻¹ = zb • B⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [hM', Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hzb0, one_smul,
        Matrix.mul_nonsing_inv _ (isUnit_det_GL _)]
    have hent : ∀ a b, ‖M' a b‖ ≤ RC := by
      intro a b
      rw [hM', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hzb, inv_inv, hB, cpt_bar_norm g hC, hwb,
        ArtinGaloisProofs.g1true.conjOf_conjOf]
      exact hζs a b
    have hdet : δ ≤ ‖M'.det‖ := by
      rw [hM', Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, norm_inv, hzb, inv_inv, hB, det_bar_norm g hC,
        hwb, ArtinGaloisProofs.g1true.conjOf_conjOf]
      have := hδC _ hζ
      rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow] at this
      exact this
    have hfin := inv_bound M' RC δ hRC1 hent hδ hdet a b
    rw [hinv] at hfin
    rw [component_scalar_mul₂, hsb]
    exact hfin.trans (le_max_right _ _)

theorem bound_B_inert (hC : ConjStd) {N : ℕ} (v : (places k).V) (hin : ¬ (places k).split v)
    (Φ : Matrix (Fin N) (Fin N) (g.Qi v hin).x.K → ℂ) (hcs : HasCompactSupport Φ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → Φ (cpt (g.Qi v hin).w s).val ≠ 0 →
      ∃ z₀ : (RamanujanSelberg.Ad k)ˣ, z₀.val * g.c z₀.val = 1 ∧
      ∀ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 → ‖pw (g.Qi v hin).w z.val‖ = ‖pw (g.Qi v hin).w z₀.val‖ →
        ∀ w, (w = (g.Qi v hin).w ∨ w = conjOf (g.Qi v hin).w) → ∀ a b, ‖(cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val a b‖ ≤ R := by
  obtain ⟨R, hR1, hR⟩ := cpt_bound (K := (g.Qi v hin).w.adicCompletion k) hcs
  have hcj : conjOf (g.Qi v hin).w = (g.Qi v hin).w := by rw [(g.hi v hin).1]; exact conj_inert v hin
  refine ⟨R, hR1, fun s hs hΦ => ⟨1, by rw [Units.val_one, map_one, one_mul], fun z hz hzn w hw a b => ?_⟩⟩
  have hw' : w = (g.Qi v hin).w := by rcases hw with h | h; exact h; rw [h, hcj]
  subst hw'
  rw [Units.val_one, map_one, norm_one] at hzn
  rw [component_scalar_mul₂, Matrix.smul_apply, smul_eq_mul, norm_mul, hzn, one_mul]
  exact hR _ (subset_tsupport _ hΦ) a b

end Ys
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
