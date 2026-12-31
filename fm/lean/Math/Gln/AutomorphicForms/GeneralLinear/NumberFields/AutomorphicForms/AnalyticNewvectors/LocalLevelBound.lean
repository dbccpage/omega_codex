import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LocalLevelBoundLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundFirstStep.LevelBoundBaseStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound

variable {k : Type} [Field k] [NumberField k]

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.LevelIffLocalLevel → LocalLevelBound.St_pol → GeneralLinearForms.Growth.LocalLevelBoundSteps.St_k1 → GeneralLinearForms.Growth.LocalLevelBoundSteps.LocalLevelBoundHeckeStep → LocalLevelBound.LevelTestFunctionTransforms → LocalLevelBound.St_top → LocalLevelBound.St_drop → GeneralLinearForms.Growth.LocalLevelBoundSteps.St_one := by
  intro hB hq1 hclsp hcau hpi hlevj polarization_condition hk1 hhk hft htop hdrop k _ _ _ _ v μ _ m d c₀ ϖ h φ₀ h₀ φ M c hUn hϖ hChr hφ hM hSmp hGs Φ hΦ hΦ0 hNF
  have B := hB.bas k
  have hq : (2 : ℝ) ≤ q v := (hq1 k).1 v
  have q0 : q v ≠ 0 := by positivity
  have nϖ : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((B.nrm v ϖ.val).2.1 1).1 hϖ
    rwa [_root_.zpow_neg_one] at this
  have w1 : ‖ϖ.val‖ < 1 := by rw [nϖ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have w0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have hCl := hclsp k _ φ Φ {v} hφ hΦ hΦ0
  have ex : ∃ N : ℕ, 1 ≤ N ∧ IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ := by
    obtain ⟨-, -, M', -, hLev⟩ := id hCl
    have hL : Lev {v} M' Φ := fun y g hy => hLev y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
    have hLj := (hlevj k v (m + 1) M' Φ).1 hL
    have s0 : pv v M'.val ≠ 0 := (Units.map (pv v).toMonoidHom M').ne_zero
    obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 s0) w1
    have t1 : ‖ϖ.val ^ (N0 + 1)‖ ≤ ‖ϖ.val‖ ^ N0 := by
      rw [norm_pow, pow_succ]
      exact mul_le_of_le_one_right (by positivity) w1.le
    refine ⟨N0 + 1, by omega, hk1 k v m c₀ ϖ _ h φ₀ h₀ Φ hUn hϖ ?_ hCl hNF ?_⟩
    · rw [norm_pow]; exact pow_lt_one₀ w0.le w1 (by omega)
    · exact fun κ hκ g => hLj κ ⟨hκ.1, fun a b => ((hκ.2 a b).trans t1).trans hN0.le⟩ g
  obtain ⟨hN1, hFx⟩ := Nat.find_spec ex
  have hmin := fun n (hn : n < Nat.find ex) => Nat.find_min ex hn
  generalize Nat.find ex = N at hN1 hFx hmin
  refine ⟨N, hN1, hFx, ?_⟩
  have t0 : ϖ.val ^ N ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have t1 : ‖ϖ.val ^ N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ w0.le w1 (by omega)
  obtain ⟨V, V0, hV⟩ := hhk k v μ m c₀ ϖ _ h φ₀ h₀ Φ hUn hϖ t0 t1 hCl hNF hFx
  obtain ⟨-, hPL, ⟨κ, κ0, hFb⟩, hcut⟩ := hft k v μ m _ _ hChr t0 t1
  have key : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ (TruncatedCornerCharacter (m := m) v (ϖ.val ^ N) ‖(ϖ.val ^ d)⁻¹‖))) Φ g = if e = 0 then ((κ : ℂ) * V) * Φ g else 0 := by
    intro e g
    rw [hFb, integralOperator_cutoff_const_mul, hV]
    split_ifs <;> ring
  have kV : conj ((κ : ℂ) * V) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact mul_ne_zero (by exact_mod_cast κ0.ne') (by exact_mod_cast V0.ne')
  have P := fun ψ hψ => polarization_condition k v μ ⟨m + 1, h, φ₀, h₀⟩ c φ M _ hφ hM hSmp hGs _ hPL ψ hψ Φ hΦ key
  obtain ⟨ω, hω, hAu⟩ := hcau k _ φ {v} hφ
  have A := hAu Φ hΦ
  have Pi := hpi k (m + 1) ω Φ Φ Φ (Nat.succ_pos m) hω A A A
  have pp : TranslatedInnerProduct Φ Φ 1 ≠ 0 := fun h0 => hΦ0 (Pi.2.2.2.2.1 h0)
  have pz : TranslatedInnerProduct (0 : G k (m + 1) → ℂ) Φ 1 = 0 := by
    have := congrFun (Pi.2.1 (-1)) 1
    simpa using this
  have hval : Valued.v (((ϖ.val ^ d)⁻¹) ^ (m + 1) / ϖ.val ^ N) = WithZero.exp (-(-((N : ℤ) + ((m : ℤ) + 1) * d))) := by
    rw [(B.nrm v _).2.1, norm_div, norm_pow, norm_inv, norm_pow, norm_pow, nϖ]
    exact inv_pow_inv_pow_div_eq_zpow _ q0 m d N
  refine ⟨fun hc => ?_, fun e he => ?_⟩
  · have T := htop k v μ m _ _ _ h φ₀ h₀ Φ hChr t0 t1 hval hCl (fun ψ hψ => by
      obtain ⟨C, C0, hC⟩ := P ψ (GeneralLinearForms.Proofs₂.LevelMeanOnSpan.translateSpan_le_of_mem {v} φ Φ hΦ hψ)
      have := hC (-((N : ℤ) + ((m : ℤ) + 1) * d))
      rw [hc, mul_zero, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left C0)
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [pow_succ'] at T hFx
    obtain ⟨D1, D2⟩ := hdrop k v μ m (ϖ.val ^ N') _ ϖ _ (finitePlaceEmbedding v) Φ hChr hϖ (pow_ne_zero _ ϖ.ne_zero)
      (by rw [norm_pow]; exact pow_le_one₀ w0.le w1.le) hFx T
    rcases Nat.eq_zero_or_pos N' with rfl | hp
    · exact hΦ0 (D2 (by simp))
    · exact hmin N' (by omega) ⟨hp, D1⟩
  · obtain ⟨C, C0, hC⟩ := P Φ hΦ
    have := hC e
    rw [hcut e (by rw [hval]; exact WithZero.exp_lt_exp.2 (by omega)), integralOperator_zero, pz, mul_zero] at this
    have h2 := mul_eq_zero.1 this.symm
    exact (mul_eq_zero.1 (h2.resolve_right pp)).resolve_left kV

end GeneralLinearForms.Proofs₂.LocalLevelBoundFirstStep.LevelBoundBaseStep
end
section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector.NewvectorExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound GeneralLinearForms.RecurrencesAndSeparation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem simple [TrivialFieldCondition k] [AdeleTopologyProperties k] (clne : LocalZetaFunction.EigenformClassNonempty) (clsp : LocalZetaFunction.ClassClosedUnderSpan) (smp : LocalZetaFunction.SimpleVectorExists) (v : Pl k) (f : Form k) (E : Eigen f) :
    ∃ φ' M, InCuspidalClass f φ' ∧ ‖pv v M.val‖ ≤ 1 ∧ IsSimpleVector v M φ' := by
  obtain ⟨φ₁, h₁⟩ := clne k f E
  obtain ⟨-, -, M, md, lev⟩ := id h₁
  have l : Lev {v} M φ₁ := fun y g hy => lev y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨φ', hφ', ne, s⟩ := smp k v f φ₁ M h₁ l
  exact ⟨φ', M, clsp k f φ₁ φ' {v} h₁ hφ'.1 ne, md.2.1 v, s⟩

theorem exists_newvector_in_span [TrivialFieldCondition k] [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (clsp : LocalZetaFunction.ClassClosedUnderSpan) (levj : LocalZetaFunction.LevelIffLocalLevel) (modv : LocalZetaFunction.ModulusWithGivenComponent) (coL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (nf : LocalLevelBound.St_nf) (inj : GeneralLinearForms.Growth.LocalLevelBoundSteps.St_inj)
    (v : Pl k) (m : ℕ) h φ₀ h₀ (c₀ : k) (ϖ : (v.adicCompletion k)ˣ) (hU : IsUnramifiedCharacterOff c₀ {v}ᶜ) (hϖ : Unif v ϖ) (φ' : G k (m + 1) → ℂ) (M : (Ad k)ˣ)
    (cl : InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ') (l : Lev {v} M φ') : ∃ Φ ∈ spn {v} φ', Φ ≠ 0 ∧ IsWhittakerNormalForm v ϖ c₀ Φ := by
  have ne : φ' ≠ 0 := by obtain ⟨hc, -⟩ := cl; exact hc.ne
  have h1 : ¬ ∀ y x, gv v y = 1 → co c₀ 0 φ' (y * up m.le_succ (finitePlaceEmbedding v x)) = 0 := fun hh =>
    ne (inj k v m c₀ h φ₀ h₀ φ' hU.1 cl φ' (self_mem_translateSpan₃ _ _) hh)
  push Not at h1
  obtain ⟨y, x, hy, hx⟩ := h1
  have ez : up m.le_succ (finitePlaceEmbedding v x : G k m) = finitePlaceEmbedding v (up m.le_succ x) := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.adelicBlockEmbed_localEmbed B.cmp v x
  rw [ez] at hx
  obtain ⟨t', t0, t1, ht⟩ := lev_R B.bas hϖ (up m.le_succ x) (M.isUnit.map (pv v)).ne_zero
  obtain ⟨M', hM'⟩ := lev_ex modv levj v (m + 1) t0 t1.le
  obtain ⟨ν, sν, hν⟩ := nf k v m c₀ M' ϖ hU hϖ
  have hΘ : (fun g => φ' (g * finitePlaceEmbedding v (up m.le_succ x))) ∈ spn {v} φ' := translate_mem_translateSpan₃ (self_mem_translateSpan₃ _ _) (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton B.cmp v _)
  have gΘ := Good_of_mem_spn clsp cl hΘ
  obtain ⟨a, b⟩ := hν _ gΘ.1 (InvQ_of_Good gΘ) ((hM' _).2 (ht φ' ((levj k v (m + 1) M φ').1 l)))
  refine ⟨_, act_mem_translateSpan₂ hΘ sν, fun h0 => hx ?_, a⟩
  have := b y hy
  rw [h0, co_zero coL, (B.co1 k (m + 1) c₀).rt 0 φ'] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector.NewvectorExistence
end
namespace GeneralLinearForms.Growth.LocalLevelBoundSteps
open GeneralLinearForms.Main.Top
theorem k1 : St_k1 := GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance.CongruenceInvariance.main s_converseTheoremPreliminaries_St_base everyPlace_iwa_holds s_EisensteinSums_St_coC s_RecurrencesAndSeparation_St_coL inj
theorem hk : LocalLevelBoundHeckeStep := GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum.LevelBoundHeckeStep.main s_converseTheoremPreliminaries_St_base numberFieldPlaces_residueCard_holds everyPlace_iwa_holds s_GodementJacquet_St_lcF s_GodementJacquet_St_lcF2 s_GodementJacquet_St_lin s_LocalZetaFunction_St_chr s_EisensteinSums_St_coC s_RecurrencesAndSeparation_St_coL s_LocalZetaFunction_levelIffLocalLevel inj local_level_bound_fourier_transform
theorem one : St_one := GeneralLinearForms.Proofs₂.LocalLevelBoundFirstStep.LevelBoundBaseStep.main s_converseTheoremPreliminaries_St_base numberFieldPlaces_residueCard_holds s_LocalZetaFunction_classClosedUnderSpan s_LocalZetaFunction_St_cau s_LocalZetaFunction_St_pi s_LocalZetaFunction_levelIffLocalLevel s_LocalLevelBound_St_pol k1 hk local_level_bound_fourier_transform s_LocalLevelBound_St_top s_LocalLevelBound_St_drop
end GeneralLinearForms.Growth.LocalLevelBoundSteps
