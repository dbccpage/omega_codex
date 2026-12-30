import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.TwoSides

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂ GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
variable {k : Type} [Field k] [NumberField k]

theorem exists_idele_inv_on_places_one_elsewhere (M : ℕ) (T : Finset (Pl k)) (h : DeepCharacters.IsPlacesOverModulus M T) : ∃ m : (Ad k)ˣ, pinf m.val = 1 ∧ (∀ u ∈ T, pv u m.val * M = 1) ∧ (∀ u ∉ T, pv u m.val = 1) ∧
    ln m = Module.finrank ℚ k * Real.log M := by
  have Bs := adelic_analysis_basis_statement k
  have M0 : (M : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.1; omega)
  let z := Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ M0)
  have hz : z.val = M := map_natCast (algebraMap k (Ad k)) M
  obtain ⟨m, h1, h2⟩ := exA adelicAnalysis_aux_three_holds T (fun u => if u ∈ T then Units.map (pv u).toMonoidHom z⁻¹ else 1) fun u hu => if_neg hu
  have h3 : ∀ u ∈ T, pv u m.val * M = 1 := fun u hu => by
    rw [h2, if_pos hu, ← map_natCast (pv u), ← hz]; exact (map_mul _ _ _).symm.trans ((congrArg _ z.inv_mul).trans (map_one _))
  have h4 : ∀ u ∉ T, pv u m.val = 1 := fun u hu => by rw [h2, if_neg hu]; rfl
  refine ⟨m, h1, h3, h4, ?_⟩
  have h5 : ∀ u, ‖pv u (m * z).val‖ = 1 := fun u => by
    rw [Units.val_mul, map_mul, hz, map_natCast]
    by_cases hu : u ∈ T
    · rw [h3 u hu, norm_one]
    have := ((Bs.nrm u M).2.1 0).1 (by
      rw [← map_natCast (algebraMap k _), ← map_natCast (algebraMap (𝓞 k) k)]
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u _).trans ((u.valuation_le_one _).eq_of_not_lt fun e => hu ((h.2 u).2 ((u.valuation_lt_one_iff_mem _).1 e))))
    simpa [h4 u hu] using this
  rw [← add_zero (ln m), ← (adelic_analysis_logarithm_statement k).rat (Units.mk0 _ M0), ← (adelic_analysis_logarithm_statement k).mul, ln, finprod_congr h5, finprod_one, mul_one, Units.val_mul, map_mul, h1, one_mul]
  rw [show pinf (Units.map _ _ : (Ad k)ˣ).val = (M : ℝ) • 1 by rw [hz, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_one], mixedEmbedding.norm_smul, map_one, mul_one, Real.log_pow, Real.log_abs]

theorem cen [AdeleTopologyProperties k] {n : ℕ} {S M g} {φ : G k n → ℂ} (hn : 0 < n) (vec : MatrixZetaIntegrals.Vec S M g φ) (m : (Ad k)ˣ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (i : ℕ) y, TranslatedInnerProduct φ φ (blockScalarDiagonal n (m ^ i) * y) = c ^ i * TranslatedInnerProduct φ φ y := by
  have mc := s_MatrixZetaIntegrals_St_mc k n S M g φ hn vec
  obtain ⟨c, hc⟩ := mc.cen m
  obtain ⟨ω, hω, hA⟩ := GeneralLinearForms.Proofs₂.GodementJacquetConvergence.exists_unitary_centralChar_automorphic vec
  refine ⟨c, ?_, fun i => ?_⟩
  · have h1 := congrArg norm (hc (blockScalarDiagonal n m)⁻¹)
    rw [mul_inv_cancel, ← (s_LocalZetaFunction_St_pi k n ω φ φ φ hn hω hA hA hA).2.2.1, ← mul_one (blockScalarDiagonal n m), hc, norm_mul, norm_conj, norm_mul, ← mul_assoc] at h1
    exact (mul_self_eq_one_iff.1 ((mul_eq_right₀ (norm_ne_zero_iff.2 mc.one)).1 h1.symm)).resolve_right fun e => by linarith [norm_nonneg c]
  induction i with
  | zero => exact fun y => by rw [pow_zero, pow_zero, one_mul]; exact congrArg _ (Units.ext (Matrix.ext fun a b => (scalar_mul_val_apply₂ 1 y a b).trans (one_mul _)))
  | succ i ih => exact fun y => by rw [pow_succ, GeneralLinearForms.Proofs₂.CuspConvolutionDiagonalElements.partialScalar_mul_units, mul_assoc, ih, hc, pow_succ, mul_assoc]

theorem _root_.GeneralLinearForms.EpsilonFactors₂.explicitGodementJacquetStep_holds : ExplicitGodementJacquetStep := by
  intro hside hlift k _ _ _
  have Bs := adelic_analysis_basis_statement k
  choose ν hν using fun u : Pl k => (s_GodementJacquet_St_lcF k u).2.1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  choose! m hm using exists_idele_inv_on_places_one_elsewhere (k := k)
  choose! N a χ' hχ using hlift.2 k
  have : ∀ M₀, ∃ T₀ : Finset (Pl k), ∀ T, DeepCharacters.IsPlacesOverModulus M₀ T → T = T₀ := fun M₀ => by
    by_cases h : ∃ T : Finset (Pl k), DeepCharacters.IsPlacesOverModulus M₀ T
    · exact h.imp fun T h T' h' => Finset.ext fun u => (h'.2 u).trans (h.2 u).symm
    · exact ⟨∅, fun T h' => absurd ⟨T, h'⟩ h⟩
  choose T₀ hT₀ using this
  refine ⟨fun M₀ j χ => conj (χ' M₀ j (T₀ M₀) χ (m M₀ (T₀ M₀) ^ (2 * j))) * gam ν (T₀ M₀) (N M₀ j (T₀ M₀) χ) (a M₀ j (T₀ M₀) χ) D (χ' M₀ j (T₀ M₀) χ), ?_⟩
  intro M₁ S f β d μ c P Q hS hPar hd hd0 hμ hG
  obtain ⟨φ₁, M, hCl₁, hMd, hlt, hLev₁, hSat₁⟩ := s_LocalZetaFunction_classNonemptyWithParameters k f S β hPar
  obtain ⟨φ, hφE, hφ0, hLev, hSmp⟩ := s_GammaMultiplicativity_existsSimpleVectorAtPlaces k S f φ₁ M hCl₁ hLev₁ hlt
  have hSat : ∀ u ∉ S, Sat u φ (β u) := fun u hu => GeneralLinearForms.Proofs₂.GodementJacquetData.satake_of_mem_span_translates adelicAnalysis_aux_three_holds S u hu φ₁ φ _ (hSat₁ u hu) hφE
  have hCl := s_LocalZetaFunction_classClosedUnderSpan k f φ₁ φ S hCl₁ hφE hφ0
  obtain ⟨g, v⟩ := s_LocalZetaFunction_St_vecC k f φ S M hCl hMd hLev fun u hu => ⟨β u, hSat u hu⟩
  have vec : MatrixZetaIntegrals.Vec S M β φ := ⟨v.bc, v.inv, v.cen, v.ne, v.lev, fun u hu => satake_parameters_unique k u f.n φ _ _ hφ0 (v.loc u hu).1 (hSat u hu) ▸ v.loc u hu⟩
  obtain ⟨A, B, hA, hA0, h⟩ := two_sides_with_constants hside hμ hCl vec hD (fun u hu => by rw [hd D hD, hd0 u hu, pow_zero]) fun u hu => ⟨hlt u hu, hSmp u hu, hG u hu⟩
  refine ⟨A, B, hA, hA0, fun M₀ T hdv hEx => ?_⟩
  simp only [← hT₀ M₀ T hEx]
  obtain ⟨m1, m2, m3, m4⟩ := hm M₀ T hEx
  obtain ⟨ω, hω, hcz⟩ := cen f.pos vec (m M₀ T)
  have hTS : T ⊆ S := fun u hu => (hS.2 u).2 (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast hdv) ((hEx.2 u).1 hu))
  refine ⟨conj ω ^ 2, by simp [hω], ?_⟩
  filter_upwards [eventually_norm_pow_mul_lt Bs M₀ T hEx M fun l => ‖pv l D.val‖, eventually_norm_pow_mul_lt Bs M₀ T hEx M fun _ => 1, eventually_gt_atTop 0] with j ha hb hj χ hDm
  obtain ⟨hDp, hch, hN, -⟩ := hχ M₀ j T χ hEx hj hDm
  generalize N M₀ j T χ = N, a M₀ j T χ = a, χ' M₀ j T χ = χ', m M₀ T = m at *
  have hN1 : ∀ l ∈ T, ‖pv l N.val‖ < ‖pv l M.val‖ := fun l hl => by rw [(hN l hl).1, norm_pow, ← mul_one (_ ^ j)]; exact hb l hl
  obtain ⟨hs, ρ, hρ, hmean⟩ := integral_twist_eq_gauss_pow (n := f.n) (M := M) hDp hD μ ν hμ hν (fun l => Units.map (pv l).toMonoidHom (m ^ (2 * j))) fun l hl => ⟨by
      have e : (pv l m.val * M₀) ^ (2 * j) = 1 := by rw [m2 l hl, one_pow]
      show pv l (m ^ (2 * j)).val = _
      rw [Units.val_pow_eq_pow_val, map_pow]
      linear_combination pv l m.val ^ (2 * j) * (hN l hl).2 - pv l a.val * e,
    (hN1 l hl).trans (hlt l (hTS hl)), by rw [Units.val_mul, map_mul, norm_mul, (hN l hl).1, norm_pow]; exact (ha l hl).le, hlt l (hTS hl)⟩
  convert h (S \ T) T N χ' (DeepCharacters.dc χ) _ (m ^ (2 * j)) _ _ ρ (Finset.sdiff_union_of_subset hTS) hρ
    ⟨hDp.ch, ⟨Finset.sdiff_disjoint, exNe M₀ T hEx⟩, fun u hu => hch u (Finset.mem_sdiff.1 hu).2, tr0 Bs T N a χ' hDp, fun u hu => hch u fun hh => hu (Finset.mem_union_right _ hh),
      fun l hl => ⟨(hN1 l hl).le, (hlt l (hTS hl)).le⟩, fun l hl => GeneralLinearForms.Proofs₂.DeepTwistGaussSums.Tch_mem_TsF adelic_analysis_basis_statement adelic_analysis_additive_character (adelicAnalysis_aux_three_holds k 1) hDp l ((hN1 l hl).trans (hlt l (hTS hl))),
      fun l hl => ⟨_, hs l hl⟩⟩
    ⟨fun u hu => Units.ext (by simp [m3 u hu]), by simp [m1], fun _ => rfl, hs, hmean⟩ (hcz (2 * j)) using 1
  · simp only [map_mul, map_pow, mul_pow, pow_mul, mul_assoc]
  · rw [ideleLogNorm_pow (adelic_analysis_logarithm_statement k), m4]; push_cast; ring

end GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
