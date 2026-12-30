import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Set Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Cv
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI Cu Fix lc)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF)
open ArchimedeanWhittakerTheory.Ker (ht_one ht_pos ht_mul ht_cont)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem radEq (b : Fin n) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b) = (adelicUnipotentRadical K (Fin n) fun a => if a ≤ b then 1 else 0).subgroupOf _ :=
  Subgroup.ext fun u => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem radMem (b : Fin n) (hb : ∃ c, b < c) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b) ∈ 𝒩 K (Fin n) := ⟨b, hb, radEq b⟩
theorem cu_of_cm {φ : GK K n → ℂ} (h : IsModerateCuspFunction φ) : Cu φ :=
  ⟨⟨h.cont, h.inv⟩, fun g b hb ν E q y => h.cusp g _ (radMem b hb) ν E q y⟩
theorem clsRep : ∃ Cf : Set (GF K n), IsCompact Cf ∧ ∀ k : GF K n, ∃ γ : GL (Fin n) K, (rationalToAdelicGL₄ K _ γ).2 * k ∈ Cf := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨Om, E, c, r, hOm, hE, hUT, hsg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  set S := (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set (GL (Fin n) (AdeleRingProduct K)))
  have hS : IsCompact S := (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt
  refine ⟨(pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S),
    (hOm.image (SymplecticTransfer.glMap_cont continuous_snd)).mul (hS.image (SymplecticTransfer.glMap_cont continuous_snd)), fun k => ?_⟩
  set g : GK K n := (pj ((1, k) : GK K n)).1
  have hg : RankinSelbergTheory.ad g = 1 := RankinSelbergTheory.absDet_normOneProjection _
  have hLd : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]; show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]; exact (congrArg Real.log hg).trans Real.log_one
  obtain ⟨γ, u, hu, t, d, hd, kk, hk, ht, hr, e⟩ := hsg (jG g) hLd
  have eg0 : jG (rationalToAdelicGL₄ K _ γ * g) = u * aT t * (LocalHarmonicAnalysis.Red.dU d * kk) := by rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact e
  have hy : LocalHarmonicAnalysis.Red.dU d * kk ∈ S := ⟨_, ⟨d, hd, rfl⟩, kk, hk, rfl⟩
  have e2 : g.2 = k := by
    show (scA (aI (-tG ((1, k) : GK K n))) * ((1, k) : GK K n)).2 = k
    simp [scA, aI]
  refine ⟨γ, ?_⟩
  have : (rationalToAdelicGL₄ K _ γ).2 * k = pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG (rationalToAdelicGL₄ K _ γ * g)) := by rw [← e2]; rfl
  rw [this, eg0, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.aT_F, mul_one]
  exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, hy, rfl⟩, rfl⟩
theorem covFin {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) {Ω : Set (GF K n)} (hΩ : IsCompact Ω) :
    ∃ t : Finset (GF K n), ∀ k ∈ Ω, ∃ c ∈ t, ∃ u ∈ U, k = c * u := by
  obtain ⟨t, -, ht⟩ := hΩ.elim_nhds_subcover (fun c => (fun u => c * u) '' (U : Set (GF K n))) fun c _ =>
    ((isOpenMap_mul_left c) _ hU).mem_nhds ⟨1, U.one_mem, mul_one c⟩
  refine ⟨t, fun k hk => ?_⟩
  obtain ⟨c, hc, u, hu, e⟩ := mem_iUnion₂.1 (ht hk)
  exact ⟨c, hc, u, hu, e.symm⟩
theorem fixEq {φ : GK K n → ℂ} {U : Subgroup (GF K n)} (hF : Fix U φ) (h : ArchimedeanGL₃ K n) (c u : GF K n) (hu : u ∈ U) :
    φ (h, c * u) = φ (h, c) := by
  rw [← hF u hu (h, c)]; congr 1; ext <;> simp
theorem grow {φ : GK K n → ℂ} (hφ : IsModerateCuspFunction φ) : ∃ N : ℕ, ∀ k : GF K n, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ArchimedeanGL₃ K n, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨U, hU, hF⟩ := hφ.lev
  obtain ⟨Cf, hC, hcl⟩ := clsRep (K := K) (n := n)
  obtain ⟨t, ht⟩ := covFin hU hC
  choose Cc Nc hc using fun c : GF K n => hφ.mod ((1, c) : GK K n)
  refine ⟨t.sup Nc, fun k => ?_⟩
  obtain ⟨γ, hγ⟩ := hcl k
  obtain ⟨c, ct, u, hu, e⟩ := ht _ hγ
  set y : ArchimedeanGL₃ K n := (rationalToAdelicGL₄ K _ γ).1
  refine ⟨|Cc c| * ArchimedeanWhittakerTheory.ht y ^ t.sup Nc, mul_nonneg (abs_nonneg _) (pow_nonneg (ht_pos _).le _), fun h => ?_⟩
  have e1 : φ (h, k) = φ (y * h, c) := by
    rw [← hφ.inv γ (h, k), ← fixEq hF _ c u hu, ← e]; rfl
  have e2 : ((1, c) : GK K n) * (y * h, 1) = (y * h, c) := by ext <;> simp
  have b := hc c (y * h)
  rw [e2] at b
  rw [e1]
  refine b.trans ((mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (ht_one _) (Finset.le_sup ct)) (pow_nonneg (ht_pos _).le _)
    (abs_nonneg _)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _) (abs_nonneg _)
theorem growOn {φ : GK K n → ℂ} (hφ : IsModerateCuspFunction φ) {N : ℕ} (hN : ∀ k : GF K n, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ArchimedeanGL₃ K n, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N)
    {Ω : Set (GF K n)} (hΩ : IsCompact Ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ArchimedeanGL₃ K n, ∀ k ∈ Ω, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨U, hU, hF⟩ := hφ.lev
  obtain ⟨t, ht⟩ := covFin hU hΩ
  choose Ck C0 hC using hN
  refine ⟨∑ c ∈ t, Ck c, Finset.sum_nonneg fun c _ => C0 c, fun h k hk => ?_⟩
  obtain ⟨c, ct, u, hu, rfl⟩ := ht k hk
  rw [fixEq hF _ c u hu]
  exact (hC c h).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := Ck) (fun c _ => C0 c) ct)
    (pow_nonneg (ht_pos _).le _))
section
variable {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {φ : GK K n → ℂ}
theorem convBd (hc : Continuous φ) {N : ℕ} {Ω : Set (GF K n)} {C : ℝ} (C0 : 0 ≤ C)
    (hb : ∀ h : ArchimedeanGL₃ K n, ∀ k ∈ Ω, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N) {b : ArchimedeanMatrixAlgebra₂ K n → ℂ}
    (tb : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test b) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h : ArchimedeanGL₃ K n, ∀ k ∈ Ω,
      ‖∫ x, b (rI x) * φ ((h, k) * (x, 1)) ∂ν‖ ≤ C' * ArchimedeanWhittakerTheory.ht h ^ N := by
  have hi : Integrable (fun x : ArchimedeanGL₃ K n => ‖b (rI x)‖ * ArchimedeanWhittakerTheory.ht x ^ N) ν :=
    ((RankinSelbergTheory.S1.tcc tb).norm.mul (ht_cont.pow N)).integrable_of_hasCompactSupport (RankinSelbergTheory.S1.tcs tb).norm.mul_right
  refine ⟨C * ∫ x, ‖b (rI x)‖ * ArchimedeanWhittakerTheory.ht x ^ N ∂ν, mul_nonneg C0 (integral_nonneg fun x => by
    have := ht_pos x; positivity), fun h k hk => ?_⟩
  have := norm_integral_le_of_norm_le (μ := ν) (f := fun x : ArchimedeanGL₃ K n => b (rI x) * φ ((h, k) * (x, 1)))
    (hi.const_mul (C * ArchimedeanWhittakerTheory.ht h ^ N)) (.of_forall fun x => ?_)
  · rw [integral_const_mul] at this
    exact this.trans (le_of_eq (by ring))
  · have e : ((h, k) : GK K n) * (x, 1) = (h * x, k) := by ext <;> simp
    rw [e, norm_mul]
    have h1 := hb (h * x) k hk
    have h2 : ArchimedeanWhittakerTheory.ht (h * x) ^ N ≤ ArchimedeanWhittakerTheory.ht h ^ N * ArchimedeanWhittakerTheory.ht x ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _
    have h3 := norm_nonneg (b (rI x))
    calc ‖b (rI x)‖ * ‖φ (h * x, k)‖ ≤ ‖b (rI x)‖ * (C * (ArchimedeanWhittakerTheory.ht h ^ N * ArchimedeanWhittakerTheory.ht x ^ N)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 C0)) h3
      _ = _ := by ring
theorem iteratedFDeriv_convolution_le_height_pow {a : ArchimedeanMatrixAlgebra₂ K n → ℂ} (hc : Continuous φ) {N : ℕ} {Ω : Set (GF K n)} {C : ℝ} (C0 : 0 ≤ C)
    (hbd : ∀ h : ArchimedeanGL₃ K n, ∀ k ∈ Ω, ‖φ (h, k)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N)
    (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) (i : ℕ) : ∃ B : ℝ, ∀ h : ArchimedeanGL₃ K n, ∀ k ∈ Ω,
      ‖iteratedFDeriv ℝ i (lc (cv ν a φ) (h, k)) 1‖ ≤ B * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨s0, S, Kc, so, s1, hS, s0S, Su, hK, hz⟩ := RankinSelbergTheory.S1.exists_smoothing_neighbourhood (K := K) (n := n) ta
  obtain ⟨d, e, Cm, Cm0, hml⟩ := RankinSelbergTheory.S1.multilinear_norm_le_of_basis_bound (V := ArchimedeanMatrixAlgebra₂ K n) i
  let bτ : (Fin i → Fin d) → ArchimedeanMatrixAlgebra₂ K n → ℂ := fun τ R => iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * R)) 1 (e τ)
  have tb : ∀ τ, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test (bτ τ) := fun τ => by
    refine ⟨?_, HasCompactSupport.intro hK fun y hy => ?_⟩
    · have hm := (RankinSelbergTheory.A1.mixed (G := RankinSelbergTheory.S1.ψa a) (O := univ) Units.isOpen isOpen_univ (RankinSelbergTheory.S1.contDiffOn_units_prod_univ ta.1) isUnit_one i).1
      have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {r} {g : V → ContinuousMultilinearMap ℝ (fun _ : Fin i => V) ℂ},
          ContDiff ℝ r g → ∀ m : Fin i → V, ContDiff ℝ r fun x => g x m :=
        fun {V} _ _ _ _ hg m => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => V) ℂ m).contDiff.comp hg
      exact key (contDiffOn_univ.1 hm) (e τ)
    · show iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * rI y)) 1 (e τ) = 0
      have : (fun M => a (Ring.inverse M * rI y)) =ᶠ[𝓝 1] fun _ => 0 :=
        mem_of_superset (so.mem_nhds s1) fun M hM => hz y hy M hM
      rw [(this.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]; rfl
  choose Cτ Cτ0 hCτ using fun τ => convBd (ν := ν) hc C0 hbd (tb τ)
  refine ⟨Cm * ∑ τ, Cτ τ, fun h k hk => ?_⟩
  have hh := ht_pos h
  have H := (RankinSelbergTheory.S1.iteratedFDeriv_convolution_eq_integral (ν := ν) ta.1 RankinSelbergTheory.A1.isEmbedding_rI.continuous (RankinSelbergTheory.S1.cont_x hc ((h, k) : GK K n)) so s1 hS s0S Su hK hz).2 i
  have E := ((RankinSelbergTheory.S1.lc_conv (ν := ν) (a := a) (φ := φ) ((h, k) : GK K n)).iteratedFDeriv ℝ i).eq_of_nhds
  show ‖iteratedFDeriv ℝ i (lc (fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν) (h, k)) 1‖ ≤ _
  rw [E, H.2, mul_assoc, Finset.sum_mul]
  refine hml _ _ (Finset.sum_nonneg fun τ _ => mul_nonneg (Cτ0 τ) (pow_nonneg hh.le _)) fun τ => ?_
  rw [ContinuousMultilinearMap.integral_apply H.1]
  refine le_trans (le_of_eq ?_) ((hCτ τ h k hk).trans (Finset.single_le_sum (f := fun τ => Cτ τ * ArchimedeanWhittakerTheory.ht h ^ N)
    (fun τ _ => mul_nonneg (Cτ0 τ) (pow_nonneg hh.le _)) (Finset.mem_univ τ)))
  congr 1; refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [_root_.smul_apply, smul_eq_mul, bτ]; ring
end
end AutomorphicRepComparison.Cv
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Set Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Cv
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI Cu Fix lc)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
variable {n : ℕ}
def frob {𝕜 : Type} [RCLike 𝕜] (B : Matrix (Fin n) (Fin n) 𝕜) : ℝ := ∑ a, ∑ b, ‖B a b‖ ^ 2
theorem frob_nonneg {𝕜 : Type} [RCLike 𝕜] (B : Matrix (Fin n) (Fin n) 𝕜) : 0 ≤ frob B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
theorem le_frob {𝕜 : Type} [RCLike 𝕜] (B : Matrix (Fin n) (Fin n) 𝕜) (a b) : ‖B a b‖ ^ 2 ≤ frob B :=
  (Finset.single_le_sum (f := fun b => ‖B a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖B a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
theorem matLe {𝕜 : Type} [RCLike 𝕜] (B : Matrix (Fin n) (Fin n) 𝕜) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ a b, ‖B a b‖ ≤ s) :
    ‖B‖ ≤ n * s := by
  rw [Matrix.linfty_opNorm_def]
  lift s to ℝ≥0 using s0
  have : (Finset.univ.sup fun i => ∑ j, ‖B i j‖₊) ≤ n * s := Finset.sup_le fun i _ => by
    have t : ∀ b, ‖B i b‖₊ ≤ s := fun b => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact h i b
    calc ∑ j, ‖B i j‖₊ ≤ ∑ j : Fin n, s := Finset.sum_le_sum fun j _ => t j
      _ = n * s := by simp
  exact_mod_cast this
variable {K : Type} [Field K] [NumberField K]
def qnorm (A : ArchimedeanMatrixAlgebra₂ K n) : ℝ := ∑ w, frob (A.1 w) + ∑ w, frob (A.2 w)
theorem frob_fst_le_qnorm (A : ArchimedeanMatrixAlgebra₂ K n) (w) : frob (A.1 w) ≤ qnorm A :=
  (Finset.single_le_sum (f := fun w => frob (A.1 w)) (fun _ _ => frob_nonneg _) (Finset.mem_univ w)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => frob_nonneg _))
theorem frob_snd_le_qnorm (A : ArchimedeanMatrixAlgebra₂ K n) (w) : frob (A.2 w) ≤ qnorm A :=
  (Finset.single_le_sum (f := fun w => frob (A.2 w)) (fun _ _ => frob_nonneg _) (Finset.mem_univ w)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => frob_nonneg _))
theorem norm_le_qnorm (A : ArchimedeanMatrixAlgebra₂ K n) : ‖A‖ ≤ n * √(qnorm A) := by
  have s0 := Real.sqrt_nonneg (qnorm A)
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => matLe _ s0 fun a b => ?_)
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => matLe _ s0 fun a b => ?_)
  · exact (le_abs_self _).trans (Real.abs_le_sqrt ((le_frob _ a b).trans (frob_fst_le_qnorm A w)))
  · exact (le_abs_self _).trans (Real.abs_le_sqrt ((le_frob _ a b).trans (frob_snd_le_qnorm A w)))
theorem contDiff_qnorm : ContDiff ℝ ∞ (qnorm : ArchimedeanMatrixAlgebra₂ K n → ℝ) := by
  have c1 (w a b) : ContDiff ℝ ∞ fun A : ArchimedeanMatrixAlgebra₂ K n => A.1 w a b :=
    (LinearMap.toContinuousLinearMap ({ toFun := fun A : ArchimedeanMatrixAlgebra₂ K n => A.1 w a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] ℝ)).contDiff
  have c2 (w a b) : ContDiff ℝ ∞ fun A : ArchimedeanMatrixAlgebra₂ K n => A.2 w a b :=
    (LinearMap.toContinuousLinearMap ({ toFun := fun A : ArchimedeanMatrixAlgebra₂ K n => A.2 w a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] ℂ)).contDiff
  exact (ContDiff.sum fun w _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ => (c1 w a b).norm_sq ℝ).add
    (ContDiff.sum fun w _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ => (c2 w a b).norm_sq ℝ)
def bumpAtOne (ε : ℝ) (M : ArchimedeanMatrixAlgebra₂ K n) : ℂ := ((Real.smoothTransition (1 - qnorm (M - 1) / ε) : ℝ) : ℂ)
theorem contDiff_bumpAtOne {ε : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (bumpAtOne (K := K) (n := n) ε) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_qnorm.comp (contDiff_id.sub contDiff_const)).div_const ε))))
theorem bump_ne {ε : ℝ} (ε0 : 0 < ε) {M : ArchimedeanMatrixAlgebra₂ K n} (h : bumpAtOne ε M ≠ 0) : qnorm (M - 1) < ε := by
  by_contra c
  refine h ?_
  have : 1 - qnorm (M - 1) / ε ≤ 0 := by
    rw [sub_nonpos, one_le_div ε0]; exact not_lt.1 c
  simp [bumpAtOne, Real.smoothTransition.zero_of_nonpos this]
theorem bump_one {ε : ℝ} : bumpAtOne ε (1 : ArchimedeanMatrixAlgebra₂ K n) = 1 := by
  have : qnorm (0 : ArchimedeanMatrixAlgebra₂ K n) = 0 := by simp [qnorm, frob]
  simp [bumpAtOne, this]
theorem exBump {U : Set (ArchimedeanGL₃ K n)} (hU : U ∈ 𝓝 1) : ∃ ε > 0, (glL (RP K) (CP K) n).Test (bumpAtOne ε) ∧
    ∀ x, qnorm (rI x - 1) < ε → x ∈ U := by
  have : ProperSpace (ArchimedeanMatrixAlgebra₂ K n) := FiniteDimensional.proper ℝ _
  have emb : IsOpenEmbedding (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := ⟨(glL (RP K) (CP K) n).emb, RankinSelbergTheory.L2.isOpen_range_archimedeanMatrix⟩
  have h1 : (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) '' U ∈ 𝓝 (1 : ArchimedeanMatrixAlgebra₂ K n) := by
    simpa using emb.isOpenMap.image_mem_nhds hU
  obtain ⟨δ, δ0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have cK : IsCompact ((rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) ⁻¹' Metric.closedBall 1 δ) :=
    (emb.isInducing.isCompact_preimage_iff (hδ.trans (image_subset_range _ _))).2 (isCompact_closedBall _ _)
  have n1 : (0 : ℝ) < n + 1 := by positivity
  have ball : ∀ x : ArchimedeanGL₃ K n, qnorm (rI x - 1) < (δ / (n + 1)) ^ 2 → rI x ∈ Metric.closedBall (1 : ArchimedeanMatrixAlgebra₂ K n) δ := fun x hx => by
    have h2 := (Real.sqrt_lt' (by positivity)).2 hx
    rw [lt_div_iff₀' n1] at h2
    have h3 := Real.sqrt_nonneg (qnorm (rI x - 1))
    have h4 : ((n : ℝ) + 1) * √(qnorm (rI x - 1)) = n * √(qnorm (rI x - 1)) + √(qnorm (rI x - 1)) := by ring
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_le_qnorm (rI x - 1)]
  refine ⟨(δ / (n + 1)) ^ 2, by positivity, ⟨contDiff_bumpAtOne, HasCompactSupport.of_support_subset_isCompact cK fun g hg =>
    ball g (bump_ne (by positivity) hg)⟩, fun x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := hδ (ball x hx)
  exact emb.injective e ▸ hy
theorem bump_re (ε : ℝ) (M : ArchimedeanMatrixAlgebra₂ K n) : ∃ s : ℝ, 0 ≤ s ∧ bumpAtOne ε M = s :=
  ⟨_, Real.smoothTransition.nonneg _, rfl⟩
theorem cont_pt {φ : GK K n → ℂ} (hφ : Continuous φ) (g : GK K n) : Continuous fun x : ArchimedeanGL₃ K n => φ (g * (x, 1)) :=
  hφ.comp (continuous_const.mul (continuous_id.prodMk continuous_const))
theorem integrable_test_mul_translate (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K n → ℂ} (t : (glL (RP K) (CP K) n).Test a)
    {φ : GK K n → ℂ} (hφ : Continuous φ) (g : GK K n) : Integrable (fun x => a (rI x) * φ (g * (x, 1))) ν :=
  (Continuous.mul t.cont (cont_pt hφ g)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right t.2)
theorem exTest {φ : GK K n → ℂ} (hφ : Continuous φ) (h0 : φ ≠ 0) :
    ∃ (ν : Measure (ArchimedeanGL₃ K n)) (a : _), ν.IsHaarMeasure ∧ (glL (RP K) (CP K) n).Test a ∧ cv ν a φ ≠ 0 := by
  obtain ⟨g₀, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  let ν : Measure (ArchimedeanGL₃ K n) := Measure.haar
  set z := conj (φ g₀) with hz
  have cf : Continuous fun x : ArchimedeanGL₃ K n => (z * φ (g₀ * (x, 1))).re :=
    Complex.continuous_re.comp (continuous_const.mul (cont_pt hφ g₀))
  have m1 : (0 : ℝ) < (z * φ (g₀ * ((1 : ArchimedeanGL₃ K n), 1))).re := by
    have : g₀ * (((1 : ArchimedeanGL₃ K n), 1) : GK K n) = g₀ := mul_one g₀
    rw [this, hz, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_pos.2 hg
  obtain ⟨ε, ε0, t, hU⟩ := exBump (K := K) ((isOpen_lt continuous_const cf).mem_nhds m1)
  refine ⟨ν, bumpAtOne ε, inferInstance, t, fun e => ?_⟩
  have e0 : ∫ x, bumpAtOne ε (rI x) * φ (g₀ * (x, 1)) ∂ν = 0 := congrFun e g₀
  have i0 := (integrable_test_mul_translate ν t hφ g₀).const_mul z
  have e1 : ∫ x, (z * (bumpAtOne ε (rI x) * φ (g₀ * (x, 1)))).re ∂ν = 0 := by
    have := Complex.reCLM.integral_comp_comm i0
    rw [integral_const_mul, e0] at this
    simpa using this
  let s : ArchimedeanGL₃ K n → ℝ := fun x => (bumpAtOne ε (rI x)).re
  have es : ∀ x, bumpAtOne ε (rI x) = s x := fun x => by
    obtain ⟨r, -, h⟩ := bump_re ε (rI x)
    simp [s, h]
  have cs : Continuous s := Complex.continuous_re.comp t.cont
  have e2 : ∀ x, (z * (bumpAtOne ε (rI x) * φ (g₀ * (x, 1)))).re = s x * (z * φ (g₀ * (x, 1))).re := fun x => by
    rw [mul_left_comm, es, Complex.re_ofReal_mul]
  simp only [e2] at e1
  have sc : HasCompactSupport s := HasCompactSupport.comp_left (g := Complex.re) t.2 (by simp)
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := ν) (x := (1 : ArchimedeanGL₃ K n))
    (f := fun x => s x * (z * φ (g₀ * (x, 1))).re) (cs.mul cf) sc.mul_right (fun x => ?_) ?_).ne' e1
  · obtain ⟨r, r0, h⟩ := bump_re ε (rI x)
    by_cases hx : bumpAtOne ε (rI x) = 0
    · simp [s, hx]
    · exact mul_nonneg (by simpa [s, h] using r0) (hU x (bump_ne ε0 hx)).le
  · have : s 1 = 1 := by simp [s, map_one, bump_one]
    simpa [this] using m1.ne'
theorem cmConv {φ : GK K n → ℂ} (h : IsModerateCuspFunction φ) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K n → ℂ}
    (ta : (glL (RP K) (CP K) n).Test a) : IsModerateCuspFunction (cv ν a φ) ∧ RankinSelbergTheory.Sm (cv ν a φ) ∧ HasUniformModerateGrowth (cv ν a φ) := by
  have hcv : Cu (cv ν a φ) := RankinSelbergTheory.S1.isBoundedCuspidal_convolution ν (cu_of_cm h) ⟨RankinSelbergTheory.S1.tcc ta, RankinSelbergTheory.S1.tcs ta⟩
  obtain ⟨N, hN⟩ := grow h
  refine ⟨⟨hcv.cont, hcv.inv, fun z => ?_, ?_, fun g => ?_, ?_⟩, RankinSelbergTheory.S1.smooth_convolution_test ta h.cont, N, fun i Ω hΩ => ?_⟩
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
    obtain ⟨C', C'0, hC'⟩ := convBd (ν := ν) (Ω := {g.2}) h.cont C0 (fun y k hk => by rw [hk]; exact hb y) ta
    refine ⟨C' * ArchimedeanWhittakerTheory.ht g.1 ^ N, N, fun y => ?_⟩
    have e : g * ((y, 1) : GK K n) = (g.1 * y, g.2) := by ext <;> simp
    show ‖∫ x, a (rI x) * φ (g * (y, 1) * (x, 1)) ∂ν‖ ≤ _
    rw [e]
    refine (hC' _ _ rfl).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ArchimedeanWhittakerTheory.Ker.ht_pos _).le (ArchimedeanWhittakerTheory.Ker.ht_mul _ _) _) C'0
  · intro g U hU ν' E q y
    obtain ⟨c, hc, e⟩ := hU
    have e' : U = LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc c) := e.trans (radEq c).symm
    subst e'
    exact hcv.cuspidalTranslate g c hc ν' E q y
  · obtain ⟨C, C0, hb⟩ := growOn h hN hΩ
    exact iteratedFDeriv_convolution_le_height_pow h.cont C0 hb ta i
end AutomorphicRepComparison.Cv
namespace AutomorphicRepComparison
theorem convM_holds : ModerateCuspConvolutionExists := fun K _ _ n _ φ h h0 => by
  obtain ⟨ν, a, hν, ta, hne⟩ := Cv.exTest h.cont h0
  haveI := hν
  exact ⟨ν, a, hν, ta, hne, Cv.cmConv h ν ta⟩
end AutomorphicRepComparison
end
end
