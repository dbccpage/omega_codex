import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Set
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.UniformModerateGrowthExponent
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI Cu Fix)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF)
variable {K : Type} [Field K] [NumberField K]
theorem rad_eq (b : Fin 2) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc b) = (adelicUnipotentRadical K (Fin 2) fun a => if a ≤ b then 1 else 0).subgroupOf _ :=
  Subgroup.ext fun u => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem rad_mem (b : Fin 2) (hb : ∃ c, b < c) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc b) ∈ 𝒩 K (Fin 2) := ⟨b, hb, rad_eq b⟩
theorem uniformGrowth_of_moderateCuspForm {φ : AdelicGLTwo₄ K → ℂ} (h : IsAdelicModerateCuspForm φ) : Cu φ := ⟨⟨h.cont, h.inv⟩, fun g b hb ν E q y => by
  set x : AdelicGLTwo₄ K := y.1 * g
  obtain ⟨c, -, hc⟩ := h.cen (aI (tG x))
  have e : ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc b), res1 (SymplecticTransfer.rt g φ) (u.1 * y) = c * res1 φ (u.1 * pj x) := fun u => by
    simp only [res1, LinearMap.funLeft_apply, SymplecticTransfer.rt, Subgroup.coe_mul]
    rw [← hc, ← mul_assoc, adelicScalar_comm, mul_assoc _ (scA _), adelicScalar_mul_normOneProj, mul_assoc]
  simp only [e]
  rw [integral_const_mul, h.cusp _ (rad_mem b hb) ν E q, mul_zero]⟩
theorem cls : ∃ Cf : Set (GF K 2), IsCompact Cf ∧ ∀ k : GF K 2, ∃ γ : GL (Fin 2) K, (rationalToAdelicGL₄ K _ γ).2 * k ∈ Cf := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin 2)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin 2) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨Om, E, c, r, hOm, hE, hUT, hsg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  set S := (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set (GL (Fin 2) (AdeleRingProduct K)))
  have hS : IsCompact S := (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt
  refine ⟨(pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S),
    (hOm.image (SymplecticTransfer.glMap_cont continuous_snd)).mul (hS.image (SymplecticTransfer.glMap_cont continuous_snd)), fun k => ?_⟩
  set g : AdelicGLTwo₄ K := (pj ((1, k) : AdelicGLTwo₄ K)).1
  have hg : RankinSelbergTheory.ad g = 1 := RankinSelbergTheory.absDet_normOneProjection _
  have hLd : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]; show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]; exact (congrArg Real.log hg).trans Real.log_one
  obtain ⟨γ, u, hu, t, d, hd, kk, hk, ht, hr, e⟩ := hsg (jG g) hLd
  have eg0 : jG (rationalToAdelicGL₄ K _ γ * g) = u * aT t * (LocalHarmonicAnalysis.Red.dU d * kk) := by rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact e
  have hy : LocalHarmonicAnalysis.Red.dU d * kk ∈ S := ⟨_, ⟨d, hd, rfl⟩, kk, hk, rfl⟩
  have e2 : g.2 = k := by
    show (scA (aI (-tG ((1, k) : AdelicGLTwo₄ K))) * ((1, k) : AdelicGLTwo₄ K)).2 = k
    simp [scA, aI]
  refine ⟨γ, ?_⟩
  have : (rationalToAdelicGL₄ K _ γ).2 * k = pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG (rationalToAdelicGL₄ K _ γ * g)) := by rw [← e2]; rfl
  rw [this, eg0, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.aT_F, mul_one]
  exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, hy, rfl⟩, rfl⟩
end GT.UniformModerateGrowthExponent
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Set Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.UniformModerateGrowthExponent
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI Cu Fix lc)
open ArchimedeanWhittakerTheory.Ker (ht_one ht_pos ht_mul ht_cont)
variable {K : Type} [Field K] [NumberField K]
theorem cov {U : Subgroup (GF K 2)} (hU : IsOpen (U : Set (GF K 2))) {Ω : Set (GF K 2)} (hΩ : IsCompact Ω) :
    ∃ t : Finset (GF K 2), ∀ k ∈ Ω, ∃ c ∈ t, ∃ u ∈ U, k = c * u := by
  obtain ⟨t, -, ht⟩ := hΩ.elim_nhds_subcover (fun c => (fun u => c * u) '' (U : Set (GF K 2))) fun c _ =>
    ((isOpenMap_mul_left c) _ hU).mem_nhds ⟨1, U.one_mem, mul_one c⟩
  refine ⟨t, fun k hk => ?_⟩
  obtain ⟨c, hc, u, hu, e⟩ := mem_iUnion₂.1 (ht hk)
  exact ⟨c, hc, u, hu, e.symm⟩
theorem fixE {φ : AdelicGLTwo₄ K → ℂ} {U : Subgroup (GF K 2)} (hF : Fix U φ) (h : ArchimedeanGL₃ K 2) (c u : GF K 2) (hu : u ∈ U) :
    φ (h, c * u) = φ (h, c) := by
  rw [← hF u hu (h, c)]; congr 1; ext <;> simp
theorem grow {φ : AdelicGLTwo₄ K → ℂ} (hφ : IsAdelicModerateCuspForm φ) : ∃ N : ℕ, ∀ k : GF K 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ArchimedeanGL₃ K 2, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨U, hU, hF⟩ := hφ.lev
  obtain ⟨Cf, hC, hcl⟩ := cls (K := K)
  obtain ⟨t, ht⟩ := cov hU hC
  choose Cc Nc hc using fun c : GF K 2 => hφ.mod ((1, c) : AdelicGLTwo₄ K)
  refine ⟨t.sup Nc, fun k => ?_⟩
  obtain ⟨γ, hγ⟩ := hcl k
  obtain ⟨c, ct, u, hu, e⟩ := ht _ hγ
  set y : ArchimedeanGL₃ K 2 := (rationalToAdelicGL₄ K _ γ).1
  refine ⟨|Cc c| * ArchimedeanWhittakerTheory.ht y ^ t.sup Nc, mul_nonneg (abs_nonneg _) (pow_nonneg (ht_pos _).le _), fun h => ?_⟩
  have e1 : φ (h, k) = φ (y * h, c) := by
    rw [← hφ.inv γ (h, k), ← fixE hF _ c u hu, ← e]; rfl
  have e2 : ((1, c) : AdelicGLTwo₄ K) * (y * h, 1) = (y * h, c) := by ext <;> simp
  have b := hc c (y * h)
  rw [e2] at b
  rw [e1]
  refine b.trans ((mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (ht_one _) (Finset.le_sup ct)) (pow_nonneg (ht_pos _).le _)
    (abs_nonneg _)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _) (abs_nonneg _)
theorem growΩ {φ : AdelicGLTwo₄ K → ℂ} (hφ : IsAdelicModerateCuspForm φ) {N : ℕ} (hN : ∀ k : GF K 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ArchimedeanGL₃ K 2, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N)
    {Ω : Set (GF K 2)} (hΩ : IsCompact Ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ArchimedeanGL₃ K 2, ∀ k ∈ Ω, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨U, hU, hF⟩ := hφ.lev
  obtain ⟨t, ht⟩ := cov hU hΩ
  choose Ck C0 hC using hN
  refine ⟨∑ c ∈ t, Ck c, Finset.sum_nonneg fun c _ => C0 c, fun h k hk => ?_⟩
  obtain ⟨c, ct, u, hu, rfl⟩ := ht k hk
  rw [fixE hF _ c u hu]
  exact (hC c h).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := Ck) (fun c _ => C0 c) ct)
    (pow_nonneg (ht_pos _).le _))
section
variable {ν : Measure (ArchimedeanGL₃ K 2)} [ν.IsHaarMeasure] {φ : AdelicGLTwo₄ K → ℂ}
theorem conv_bd (hc : Continuous φ) {N : ℕ} {Ω : Set (GF K 2)} {C : ℝ} (C0 : 0 ≤ C)
    (hb : ∀ h : ArchimedeanGL₃ K 2, ∀ k ∈ Ω, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N) {b : ArchimedeanMatrixAlgebra₂ K 2 → ℂ}
    (tb : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) 2).Test b) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h : ArchimedeanGL₃ K 2, ∀ k ∈ Ω,
      ‖∫ x, b (rI x) * φ ((h, k) * (x, 1)) ∂ν‖ ≤ C' * ArchimedeanWhittakerTheory.ht h ^ N := by
  have hi : Integrable (fun x : ArchimedeanGL₃ K 2 => ‖b (rI x)‖ * ArchimedeanWhittakerTheory.ht x ^ N) ν :=
    ((RankinSelbergTheory.S1.tcc tb).norm.mul (ht_cont.pow N)).integrable_of_hasCompactSupport (RankinSelbergTheory.S1.tcs tb).norm.mul_right
  refine ⟨C * ∫ x, ‖b (rI x)‖ * ArchimedeanWhittakerTheory.ht x ^ N ∂ν, mul_nonneg C0 (integral_nonneg fun x => by
    have := ht_pos x; positivity), fun h k hk => ?_⟩
  have := norm_integral_le_of_norm_le (μ := ν) (f := fun x : ArchimedeanGL₃ K 2 => b (rI x) * φ ((h, k) * (x, 1)))
    (hi.const_mul (C * ArchimedeanWhittakerTheory.ht h ^ N)) (.of_forall fun x => ?_)
  · rw [integral_const_mul] at this
    exact this.trans (le_of_eq (by ring))
  · have e : ((h, k) : AdelicGLTwo₄ K) * (x, 1) = (h * x, k) := by ext <;> simp
    rw [e, norm_mul]
    have h1 := hb (h * x) k hk
    have h2 : ArchimedeanWhittakerTheory.ht (h * x) ^ N ≤ ArchimedeanWhittakerTheory.ht h ^ N * ArchimedeanWhittakerTheory.ht x ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _
    have h3 := norm_nonneg (b (rI x))
    calc ‖b (rI x)‖ * ‖φ (h * x, k)‖ ≤ ‖b (rI x)‖ * (C * (ArchimedeanWhittakerTheory.ht h ^ N * ArchimedeanWhittakerTheory.ht x ^ N)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 C0)) h3
      _ = _ := by ring
set_option backward.isDefEq.respectTransparency false in
theorem norm_iteratedFDeriv_cv_le_ht_pow {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} (hc : Continuous φ) {N : ℕ} {Ω : Set (GF K 2)} {C : ℝ} (C0 : 0 ≤ C)
    (hbd : ∀ h : ArchimedeanGL₃ K 2, ∀ k ∈ Ω, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N)
    (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) 2).Test a) (i : ℕ) : ∃ B : ℝ, ∀ h : ArchimedeanGL₃ K 2, ∀ k ∈ Ω,
      ‖iteratedFDeriv ℝ i (lc (cv ν a φ) (h, k)) 1‖ ≤ B * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨s0, S, Kc, so, s1, hS, s0S, Su, hK, hz⟩ := RankinSelbergTheory.S1.exists_smoothing_neighbourhood (K := K) (n := 2) ta
  obtain ⟨d, e, Cm, Cm0, hml⟩ := RankinSelbergTheory.S1.multilinear_norm_le_of_basis_bound (V := ArchimedeanMatrixAlgebra₂ K 2) i
  let bτ : (Fin i → Fin d) → ArchimedeanMatrixAlgebra₂ K 2 → ℂ := fun τ R => iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * R)) 1 (e τ)
  have tb : ∀ τ, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) 2).Test (bτ τ) := fun τ => by
    refine ⟨?_, HasCompactSupport.intro hK fun y hy => ?_⟩
    · have hm := (RankinSelbergTheory.A1.mixed (G := RankinSelbergTheory.S1.ψa a) (O := univ) Units.isOpen isOpen_univ (RankinSelbergTheory.S1.contDiffOn_units_prod_univ ta.1) isUnit_one i).1
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ArchimedeanMatrixAlgebra₂ K 2) ℂ (e τ)).contDiff.comp (contDiffOn_univ.1 hm)
    · show iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * rI y)) 1 (e τ) = 0
      have : (fun M => a (Ring.inverse M * rI y)) =ᶠ[𝓝 1] fun _ => 0 :=
        mem_of_superset (so.mem_nhds s1) fun M hM => hz y hy M hM
      rw [(this.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]; rfl
  choose Cτ Cτ0 hCτ using fun τ => conv_bd (ν := ν) hc C0 hbd (tb τ)
  refine ⟨Cm * ∑ τ, Cτ τ, fun h k hk => ?_⟩
  have hh := ht_pos h
  have H := (RankinSelbergTheory.S1.iteratedFDeriv_convolution_eq_integral (ν := ν) ta.1 RankinSelbergTheory.A1.isEmbedding_rI.continuous (RankinSelbergTheory.S1.cont_x hc ((h, k) : AdelicGLTwo₄ K)) so s1 hS s0S Su hK hz).2 i
  have E := ((RankinSelbergTheory.S1.lc_conv (ν := ν) (a := a) (φ := φ) ((h, k) : AdelicGLTwo₄ K)).iteratedFDeriv ℝ i).eq_of_nhds
  show ‖iteratedFDeriv ℝ i (lc (fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν) (h, k)) 1‖ ≤ _
  rw [E, H.2, mul_assoc, Finset.sum_mul]
  refine hml _ _ (Finset.sum_nonneg fun τ _ => mul_nonneg (Cτ0 τ) (pow_nonneg hh.le _)) fun τ => ?_
  rw [ContinuousMultilinearMap.integral_apply H.1]
  refine le_trans (le_of_eq ?_) ((hCτ τ h k hk).trans (Finset.single_le_sum (f := fun τ => Cτ τ * ArchimedeanWhittakerTheory.ht h ^ N)
    (fun τ _ => mul_nonneg (Cτ0 τ) (pow_nonneg hh.le _)) (Finset.mem_univ τ)))
  congr 1; refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, bτ]; ring
end
end GT.UniformModerateGrowthExponent
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Set Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI Cu Fix lc)
theorem convM : ConvM := fun K _ _ φ ν a h hν ta hne => by
  haveI := hν
  have hcv : Cu (cv ν a φ) := RankinSelbergTheory.S1.isBoundedCuspidal_convolution ν (UniformModerateGrowthExponent.uniformGrowth_of_moderateCuspForm h) ⟨RankinSelbergTheory.S1.tcc ta, RankinSelbergTheory.S1.tcs ta⟩
  obtain ⟨N, hN⟩ := UniformModerateGrowthExponent.grow h
  refine ⟨⟨hcv.cont, hcv.inv, fun z => ?_, ?_, fun g => ?_, ?_, hne⟩, RankinSelbergTheory.S1.smooth_convolution_test ta h.cont, N, fun i Ω hΩ => ?_⟩
  · obtain ⟨c, c1, hc⟩ := h.cen z
    refine ⟨c, c1, fun g => ?_⟩
    show ∫ x, a (rI x) * φ (scA z * g * (x, 1)) ∂ν = c * ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [mul_assoc, hc]; ring
  · obtain ⟨U, hU, hF⟩ := h.lev
    exact ⟨U, hU, RankinSelbergTheory.S1.fix_conv hF⟩
  · obtain ⟨C, C0, hb⟩ := hN g.2
    obtain ⟨C', C'0, hC'⟩ := UniformModerateGrowthExponent.conv_bd (ν := ν) (Ω := {g.2}) h.cont C0 (fun y k hk => by rw [hk]; exact hb y) ta
    refine ⟨C' * ArchimedeanWhittakerTheory.ht g.1 ^ N, N, fun y => ?_⟩
    have e : g * ((y, 1) : AdelicGLTwo₄ K) = (g.1 * y, g.2) := by ext <;> simp
    show ‖∫ x, a (rI x) * φ (g * (y, 1) * (x, 1)) ∂ν‖ ≤ _
    rw [e]
    refine (hC' _ _ rfl).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ArchimedeanWhittakerTheory.Ker.ht_pos _).le (ArchimedeanWhittakerTheory.Ker.ht_mul _ _) _) C'0
  · intro U hU ν' E q g
    obtain ⟨c, hc, e⟩ := hU
    have e' : U = LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc c) := e.trans (UniformModerateGrowthExponent.rad_eq c).symm
    subst e'
    have := hcv.cuspidalTranslate 1 c hc ν' E q g
    have e1 : SymplecticTransfer.rt (1 : AdelicGLTwo₄ K) (cv ν a φ) = cv ν a φ := funext fun g => by simp [SymplecticTransfer.rt]
    rwa [e1] at this
  · obtain ⟨C, C0, hb⟩ := UniformModerateGrowthExponent.growΩ h hN hΩ
    exact UniformModerateGrowthExponent.norm_iteratedFDeriv_cv_le_ht_pow h.cont C0 hb ta i
end GT
end
end
