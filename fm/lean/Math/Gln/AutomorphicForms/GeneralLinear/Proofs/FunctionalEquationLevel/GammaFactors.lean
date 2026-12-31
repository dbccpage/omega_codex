import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.CriticalLineModulus

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelGammaFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.FunctionalEquationLevel GeneralLinearForms.Proofs₂.EulerFactorConjugation

theorem exT (hq : NumberFieldPlaces.St_q1) (h3 : NumberFieldPlaces.St_q3) (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) : ∃ (M : ℕ) (T : Finset (Pl k)), DeepCharacters.IsPlacesOverModulus M T ∧ S ⊆ T := by
  obtain ⟨hq2, -, -⟩ := hq k
  have pos : 0 < ∏ v ∈ S, Ideal.absNorm v.asIdeal := Finset.prod_pos fun v _ => by
    have := hq2 v
    unfold q at this
    have h : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
    exact_mod_cast h
  set M := 2 * ∏ v ∈ S, Ideal.absNorm v.asIdeal with hM
  obtain ⟨T, hT, -⟩ := h3 k (M : 𝓞 k) (Nat.cast_ne_zero.2 (by omega))
  refine ⟨M, T, ⟨by omega, hT⟩, fun v hv => (hT v).2 ?_⟩
  obtain ⟨c, hc⟩ : Ideal.absNorm v.asIdeal ∣ M := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hv) 2
  rw [hc, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → RankinSelbergIntegrals.St_ok0 → EulerProductPoles.St_eul → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → WhittakerExponentBound.CharacterValuesInfinite → ArchimedeanParameters.GodementJacquetRamifiedTwist → St_gam := by
  intro hq h3 ok heul heb hz hGA k _ _ _ _ μ A f S a L hSD hPar hL
  obtain ⟨M, T, hEx, hST⟩ := exT hq h3 k S
  obtain ⟨hq2, -, -⟩ := hq k
  have hParT : Par f T a := fun v hv => hPar v fun h => hv (hST h)
  have hcu : satakeSystemTheory.Cusp T a := ⟨f, hParT⟩
  have api := ok.api k
  obtain ⟨j₀, hj⟩ := hGA k ℝ _ A μ hSD M T f a L hEx hParT hL
  obtain ⟨ζ, j, hjj, χ, hχ, -⟩ := (hz M (M + 1) j₀ hEx.1 (by have := hEx.1; omega) (by simp)).1.nonempty
  obtain ⟨H, H', c, b, dH, dH', hc, hE, hE', fe⟩ := hj j hjj χ hχ
  refine line H H' _ _ c b dH dH' hc (continuous_finsetProd _ fun i _ => (heb ℝ (L i)).2.1.continuous)
    (continuous_finsetProd _ fun i _ => (heb ℝ (L i)).1.continuous) ?_ ?_ fe
  · obtain ⟨n, -, hn⟩ := api.card T a hcu
    obtain ⟨C, hC⟩ := heul k n
    refine ⟨3, ((hC T (fun v => (a v).map (· * DeepCharacters.dc χ v)) H (fun v hv => ⟨by simp [hn v hv], fun z hz => ?_⟩) hE).1 3 (by simp; norm_num)).1⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have h1 := (api.uni T a hcu v hv).2 w hw
    have h2 : ‖DeepCharacters.dc χ v‖ ≤ 1 := χ.norm_le_one _
    have h3 := hq2 v
    rw [norm_mul]
    have h4 : ‖w‖ ≤ q v := by nlinarith [norm_nonneg w]
    nlinarith [norm_nonneg w, norm_nonneg (DeepCharacters.dc χ v)]
  · intro s hs
    have hs2 : (2 : ℝ) < (conj s).re := by simpa using hs
    have hp := (hE (conj s) hs2).map (starRingEnd ℂ) Complex.continuous_conj
    refine (hE' s hs).unique ?_
    convert hp using 1
    funext v
    simp only [Function.comp, map_inv₀, eul_conj, conj_residueCard_cpow_conj]
    rw [map_inv_mul_eq_map_conj (a v.1) (DeepCharacters.dc χ v.1) (api.uni T a hcu v.1 v.2).1 (dinv χ _)]

end GeneralLinearForms.Proofs₂.LevelGammaFactors
