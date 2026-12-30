import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.FactorNormBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open IsDedekindDomain HeightOneSpectrum

section Ms
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem mix_Φ_fac {n : ℕ} (P : Finset (places k).V) (D D' : FiniteLocalData g n) (s : RamanujanSelberg.G k (2 * n + 1)) :
    (FiniteLocalData.mix P D' D).Φ s = ∏ᶠ v, (if v ∈ P then fac g D' v s else fac g D v s) := by
  unfold FiniteLocalData.Φ
  apply finprod_congr
  intro v
  by_cases hv : v ∈ P
  · simp only [FiniteLocalData.mix, hv, if_true, fac]
  · simp only [FiniteLocalData.mix, hv, if_false, fac]

theorem prod_conj_norm (hC : ConjStd) (z : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1) (T : Finset (RamanujanSelberg.Pl k))
    (hT : ∀ w ∈ T, conjOf w ∈ T) : ∏ w ∈ T, ‖pw w z.val‖ = 1 := by
  have e : ∏ w ∈ T, ‖pw w z.val‖ = ∏ w ∈ T, ‖pw (conjOf w) z.val‖ :=
    Finset.prod_nbij' conjOf conjOf (fun a ha => hT a ha) (fun a ha => hT a ha)
      (fun a _ => ArtinGaloisProofs.g1true.conjOf_conjOf a) (fun a _ => ArtinGaloisProofs.g1true.conjOf_conjOf a)
      (fun a _ => by rw [ArtinGaloisProofs.g1true.conjOf_conjOf])
  have e2 : (∏ w ∈ T, ‖pw w z.val‖) * (∏ w ∈ T, ‖pw w z.val‖) = 1 := by
    conv_lhs => arg 2; rw [e]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun w _ => norm_z g hC z hz w)
  have h0 : 0 ≤ ∏ w ∈ T, ‖pw w z.val‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  nlinarith

theorem norm_L_one (L : ℕ) (w : RamanujanSelberg.Pl k) (h : (L : 𝓞 k) ∉ w.asIdeal) : ‖(L : w.adicCompletion k)‖ = 1 := by
  have := (FinitePlace.norm_eq_one_iff_notMem (K := k) w (L : 𝓞 k)).2 h
  simpa [map_natCast] using this

theorem minor_of_supp (hC : ConjStd) {N : ℕ} (L : ℕ) (hL : 0 < L) (s : RamanujanSelberg.G k N) (z : (RamanujanSelberg.Ad k)ˣ)
    (hz : z.val * g.c z.val = 1)
    (hs : ∀ (w : RamanujanSelberg.Pl k) (i j : Fin N), Valued.v ((L : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val i j) ≤ 1)
    (r : ℕ) (h : r ≤ N) (T : Finset (RamanujanSelberg.Pl k)) (hT : ∀ w ∈ T, conjOf w ∈ T)
    (hLT : ∀ w : RamanujanSelberg.Pl k, (L : 𝓞 k) ∈ w.asIdeal → w ∈ T) :
    ∏ w ∈ T, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤
      ((∏ w ∈ (Ideal.finite_factors (I := Ideal.span {(L : 𝓞 k)})
        (by rw [_root_.Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hL.ne')).toFinset,
        ‖(L : w.adicCompletion k)‖) ^ r)⁻¹ := by
  set Wd := (Ideal.finite_factors (I := Ideal.span {(L : 𝓞 k)})
        (by rw [_root_.Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hL.ne')).toFinset with hWd
  have hLpos : ∀ w : RamanujanSelberg.Pl k, 0 < ‖(L : w.adicCompletion k)‖ := by
    intro w; apply norm_pos_iff.2; exact_mod_cast hL.ne'
  have hzpos : ∀ w : RamanujanSelberg.Pl k, 0 < ‖pw w z.val‖ := fun w => norm_pos_iff.2 (pw_units_val_ne_zero w z)
  have per : ∀ w : RamanujanSelberg.Pl k, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ ((‖(L : w.adicCompletion k)‖ * ‖pw w z.val‖) ^ r)⁻¹ := by
    intro w
    have hin : ArtinGalois.KA.lowMinor ((L : w.adicCompletion k) • (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val) r h ∈ w.adicCompletionIntegers k := by
      unfold ArtinGalois.KA.lowMinor
      refine det_mem_sub (w.adicCompletionIntegers k).toSubring _ (fun i j => ?_)
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact (mem_adicCompletionIntegers _ _ _).2 (hs w _ _)
    have hn := (norm_le_one_iff_mem w _).2 hin
    rw [component_scalar_mul₂, lowMinor_smul, lowMinor_smul, norm_mul, norm_mul, norm_pow, norm_pow] at hn
    have hX : 0 < (‖(L : w.adicCompletion k)‖ * ‖pw w z.val‖) ^ r := pow_pos (mul_pos (hLpos w) (hzpos w)) r
    rw [← one_div, le_div_iff₀ hX]
    calc ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ * (‖(L : w.adicCompletion k)‖ * ‖pw w z.val‖) ^ r
        = ‖(L : w.adicCompletion k)‖ ^ r * (‖pw w z.val‖ ^ r * ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖) := by ring
      _ ≤ 1 := hn
  have hsub : Wd ⊆ T := by
    intro w hw
    rw [hWd, Set.Finite.mem_toFinset] at hw
    exact hLT w (Ideal.dvd_span_singleton.1 hw)
  have hLT' : ∏ w ∈ Wd, ‖(L : w.adicCompletion k)‖ = ∏ w ∈ T, ‖(L : w.adicCompletion k)‖ := by
    refine Finset.prod_subset hsub (fun w _ hw => norm_L_one L w ?_)
    intro hm; apply hw
    rw [hWd, Set.Finite.mem_toFinset]
    exact Ideal.dvd_span_singleton.2 hm
  calc ∏ w ∈ T, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ ∏ w ∈ T, ((‖(L : w.adicCompletion k)‖ * ‖pw w z.val‖) ^ r)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => per w)
    _ = ((∏ w ∈ T, ‖(L : w.adicCompletion k)‖) ^ r * (∏ w ∈ T, ‖pw w z.val‖) ^ r)⁻¹ := by
        rw [Finset.prod_inv_distrib, Finset.prod_pow, Finset.prod_mul_distrib, mul_pow]
    _ = ((∏ w ∈ Wd, ‖(L : w.adicCompletion k)‖) ^ r)⁻¹ := by
        rw [prod_conj_norm g hC z hz T hT, one_pow, mul_one, hLT']

end Ms
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
