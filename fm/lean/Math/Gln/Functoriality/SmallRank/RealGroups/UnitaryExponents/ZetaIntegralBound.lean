import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.ZetaIntegralConvergence
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Statements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.RealPlaceEstimates
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem psiConv_one (hE : ConjugateRankinSelbergEntire) (hF : FacEx) (hd : Decay) (hEu : Euler) (hn : 0 < n) {π : Cusp K (Fin n)}
    (u : π.Unitary) (a : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (ha : ∀ y, (a y).im = 0 ∧ 0 ≤ (a y).re)
    {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {DN : Set (G K n)} (hDN : IsRationalFundamentalDomain 0 μ DN) {φ : G K n → ℂ}
    (hφ : H.HasProductWhittakerFunction π φ) : ∃ ε C : ℝ, 0 < ε ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ ε →
      ENNReal.ofReal (σ - 1) * ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ ^ 2 * ‖pureTensor₃ a (EqualRankIntegral.PhF (oneΦ K n)) (lr g)‖ₑ *
        ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨hm, hsc, wA, W, wc, hW, hWK⟩ := hφ
  set Φ := pureTensor₃ a (EqualRankIntegral.PhF (oneΦ K n)) with hΦd
  have haNR : ∀ y, IsNonnegReal (a y) := fun y => ⟨(a y).re, (ha y).2, Complex.ext rfl (by simp [(ha y).1])⟩
  have LD := le_bar hn (hF K n π true hn u).1 hW
  by_cases hz : (∀ g, PartialWhittakerCoefficient (χb K true) 1 φ g = 0) ∨ fA wA a 1 0 = 0 ∨ ∃ v, EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) 0 v = 0
  · refine ⟨1, 0, one_pos, fun σ τ _ _ _ => ?_⟩
    have z : ∀ g, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) = 0 := fun g => by
      rcases hz with h | h | ⟨v, hv⟩
      · simp [h g]
      · have : fA wA a 1 ((σ + τ : ℝ) : ℂ) = 0 := funext fun x => by rw [fA_eq_fA_zero_mul_cpow, congrFun h x]; simp
        rw [target_eq LD hWK a σ τ g, fA_adI_cpow_eq_fA_add, this]
        simp [pW]
      · rw [target_eq LD hWK a σ τ g, LocalIntegrandEulerProduct.pW_eq_zero_of_local_eq_zero (LD.FF_almostEverywhereSpherical σ) _ (show EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) σ v = 0 from
          funext fun g => by rw [localRankinSelbergIntegrand_scale, congrFun hv g]; simp)]
        simp
    simp [z]
  push Not at hz
  obtain ⟨⟨g₀, hg₀⟩, nd1, nd2⟩ := hz
  have hwN := norm_unipotent_mul_of_whittakerCoefficient_ne_zero hsc hWK hg₀
  obtain ⟨DP, hDP⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 (n - 1)
  obtain ⟨ν, hν⟩ := (L1.sec K n).1
  obtain ⟨c, c0, E⟩ := LocalIntegrandEulerProduct.euler_ex hEu hμ hDN hν
  obtain ⟨-, μ₁, D₁, hμ₁, hD₁, -⟩ := π.2
  obtain ⟨T, Fx, Fd, F1, hsph, hprod⟩ := WhittakerEstimates.finPart hE hF π W hn u hW
  obtain ⟨U, Uo, Uf⟩ := hsc.lev
  have finiteSchwartzBruhat_prod₂ : D.FiniteSchwartzBruhat (EqualRankIntegral.PhF (oneΦ K n)) := (D.isLocalBruhatFamily_of_admissible admOne).finiteSchwartzBruhat_prod₂
  obtain ⟨Lt, Lt0, hten⟩ := D.pureTensor_bound_of_seminorms finiteSchwartzBruhat_prod₂
  have hb : ∀ k : ℕ, ∃ A, Bd Lt k A Φ ∧ Bd Lt k A (FT Φ) := fun k => by
    obtain ⟨m, C, -, h⟩ := hten k
    obtain ⟨B, hB⟩ := D.exists_schwartzSeminormsBounded m a
    exact ⟨C * B, h a B hB⟩
  have hSB : RapidDecayWithFourier Φ := D.sb_of_schwartzBruhat_tensor a finiteSchwartzBruhat_prod₂
  have hΦc : Continuous Φ := hSB.1.1
  have dat := dat_of u hm hsc Uf hSB hb
  haveI := hμ
  haveI := hμ₁
  obtain ⟨H, Hd, H1⟩ := exists_entire_eq_mul_equalRankIntegral hd hn hDP hD₁ Uo Lt0 dat
  obtain ⟨s₀, hs₀, descentField1⟩ := id u
  have hfinDP : ∀ σ : ℝ, 1 < σ → ∫⁻ g in DP, ‖φ g‖ₑ ^ 2 * wt Φ σ g ∂μ ≠ ⊤ := fun σ hσ => by
    obtain ⟨k, C, hJ⟩ := EqualRankIntegral.auxiliary_statement_holds₂ (D.jl hd) hn hμ hDP Uo Lt0 hσ
    obtain ⟨B, hB⟩ := hsc.bd k
    obtain ⟨A, hA, -⟩ := hb k
    have := hJ.sq hsc Uf hB hs₀ (descentField1 φ hm) hA
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) this)
    refine lintegral_congr fun g => ?_
    simp only [wt]; ring
  have U1 := fun (s : ℂ) (hs : 1 < s.re) => rankinSelbergIntegral_star_eq_whittaker_integral hn hDP hDN hsc hΦc s (hfinDP s.re hs)
  have IE : ∀ s g, PartialWhittakerCoefficient (χb K true) 1 φ g * conj (PartialWhittakerCoefficient (χb K true) 1 φ g) * rho Φ s g =
      pW (fA wA a 1 s) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s) g := fun s g => by
    rw [← integrand_eq LD wA a 1 s g, ← hWK]; simp only [Pi.one_apply, one_mul]; rfl
  have iI : ∀ s : ℂ, 1 < s.re → IntegrableOn (pW (fA wA a 1 s) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s)) DN μ :=
    fun s hs => by simpa only [IE] using (U1 s hs).2.1
  have fAc := fun s => continuous_fA wc a.continuous s
  have fAN := fA_mul_of_InN hn hwN a
  have iP : ∀ s : ℂ, 1 < s.re → IntegrableOn (pW (fA wA a 1 s) (LocalIntegrandOrIndicator T W s)) DN μ := fun s hs =>
    Integrable.mono' (iI s hs).norm (continuous_pW (fAc s) (aeS_Fo s) (continuous_Fo LD s)).aestronglyMeasurable
      (Eventually.of_forall fun g => norm_pW_Fo_le LD hsph _ s g)
  have bI : ∀ s : ℂ, 1 < s.re → HasProd (fun v => intN (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v))
      ((∏ v ∈ T, PsiE (W v) (ConjWhittakerFamily W v) (oneΦ K n v) s) * (Fx s / (s - 1))) := fun s hs =>
    HasProd.mul_compl (s := (T : Set (Pl K))) (T.hasProd (fun v => intN (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v))) (hprod s hs)
  have eI := fun (s : ℂ) (hs : 1 < s.re) => integral_pW_eq_mul_of_hasProd E (fAc s) (fAN s) (LD.continuous_localRankinSelbergIntegrand s)
    (fun v u hu g => LD.localRankinSelbergIntegrand_unipotent_mul s v hu g) (LD.FF_almostEverywhereSpherical s) (iI s hs) (bI s hs)
  have eJ : ∀ s : ℂ, 1 < s.re → EqualRankIntegral₂ μ DP φ (star φ) Φ s =
      ∫ g in DN, pW (fA wA a 1 s) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s) g ∂μ := fun s hs => by
    rw [(U1 s hs).2.2]; exact integral_congr_ae (Eventually.of_forall fun g => IE s g)
  have key : ∀ s : ℂ, 1 < s.re → s * (∫ g in DN, pW (fA wA a 1 s) (LocalIntegrandOrIndicator T W s) g ∂μ) * Fx s = H s := fun s hs => by
    have s1 : s - 1 ≠ 0 := fun e => by
      have : s = 1 := sub_eq_zero.1 e
      subst this; simp at hs
    have eP := integral_pW_eq_mul_of_hasProd E (fAc s) (fAN s) (continuous_Fo LD s) (fun v u hu g => Fo_uniT_mul LD s v hu g) (aeS_Fo s) (iP s hs)
      (hasProd_intN_Fo T W s)
    rw [H1 s hs, eJ s hs, eI s hs, eP]
    field_simp
  have fin : ∀ σ : ℝ, 1 < σ → ∫⁻ g in DN, ‖pW (fA wA a 1 σ) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) σ) g‖ₑ ∂μ ≠ ⊤ :=
    fun σ hσ => by
      have h1 := (U1 σ (by simpa using hσ)).1
      refine ne_top_of_le_ne_top (hfinDP σ hσ) (le_trans (le_of_eq (lintegral_congr fun g => ?_)) h1)
      rw [← IE, enorm_mul, enorm_mul, rho_enorm, sq]
      congr 2
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  obtain ⟨ε, ε0, ε1, i1, i2⟩ := landau_step hn hDN E LD hsph wc hwN a.continuous haNR Hd Fd F1 key fin nd1 nd2
  set f : ArchimedeanGL₃ K n → ℝ := fun x => ‖fA wA a 1 0 x‖ with hfd
  set ℓ : ArchimedeanGL₃ K n → ℝ := fun x => Real.log (adI x) with hℓd
  have fexp : ∀ (t : ℝ) x, f x * Real.exp (t * ℓ x) = ‖fA wA a 1 (t : ℂ) x‖ := fun t x => by
    rw [fA_eq_fA_zero_mul_cpow _ _ _ (t : ℂ) x, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x), Complex.ofReal_re,
      Real.rpow_def_of_pos (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x), mul_comm t]
  obtain ⟨M, hM⟩ := HeckeEigenvalueBound.ratio_bd ν (f := f) (ℓ := ℓ) (fAc 0).norm.measurable (fun x => norm_nonneg _)
    LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.measurable.log ε0 ε1 (by simpa only [fexp] using i1.norm) (by simpa only [fexp] using i2.norm)
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((Hd.continuous.comp Complex.continuous_ofReal).continuousOn)
  have MH0 : 0 ≤ MH := (norm_nonneg _).trans (hMH 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨ε, max M 0 * MH, ε0, fun σ τ hσ hσ2 hτ => ?_⟩
  have hσ' : 1 < (σ : ℂ).re := by simpa using hσ
  obtain ⟨iστ, hle⟩ := hM σ τ hσ hσ2 hτ
  have A_eq : ∀ t : ℝ, ∫ x, fA wA a 1 (t : ℂ) x ∂ν = ((∫ x, f x * Real.exp (t * ℓ x) ∂ν : ℝ) : ℂ) := fun t => by
    rw [integral_eq_ofReal_integral_norm_of_isNonnegReal (isNonnegReal_fA_ofReal wA haNR t)]; simp only [fexp]
  have hint : ∀ v, Integrable (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) σ v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) :=
    (integrable_factors_of_integrableOn_pW E (fAc σ) (fAN σ) (LD.continuous_localRankinSelbergIntegrand σ) (fun v u hu g => LD.localRankinSelbergIntegrand_unipotent_mul σ v hu g) (LD.FF_almostEverywhereSpherical σ) (iI σ hσ')
      (fA_ne_zero nd1 σ) (localRankinSelbergIntegrand_ne nd2 σ)).2
  have sm := HeckeEigenvalueBound.summable_integral_localIntegrand_sub_one LD T hsph σ hint (hprod σ hσ')
  have iA : Integrable (fA wA a 1 ((σ + τ : ℝ) : ℂ)) ν :=
    Integrable.mono' iστ (fAc _).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [← fexp])
  have iτ : IntegrableOn (pW (fA wA a 1 ((σ + τ : ℝ) : ℂ)) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) σ)) DN μ :=
    (E _ _ (fAc _) (fAN _) (LD.continuous_localRankinSelbergIntegrand σ) (fun v u hu g => LD.localRankinSelbergIntegrand_unipotent_mul σ v hu g) (LD.FF_almostEverywhereSpherical σ)).2 iA hint sm
  have eτ := integral_pW_eq_mul_of_hasProd E (fAc _) (fAN _) (LD.continuous_localRankinSelbergIntegrand σ) (fun v u hu g => LD.localRankinSelbergIntegrand_unipotent_mul σ v hu g) (LD.FF_almostEverywhereSpherical σ) iτ (bI σ hσ')
  have e0 := eI σ hσ'
  set b := (∏ v ∈ T, PsiE (W v) (ConjWhittakerFamily W v) (oneΦ K n v) (σ : ℂ)) * (Fx σ / (σ - 1)) with hbd
  set aσ := ∫ x, f x * Real.exp (σ * ℓ x) ∂ν
  set aστ := ∫ x, f x * Real.exp ((σ + τ) * ℓ x) ∂ν
  have aσ0 : 0 ≤ aσ := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have aστ0 : 0 ≤ aστ := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  set β := c * b.re
  have NRτ : ∀ g, IsNonnegReal (pW (fA wA a 1 ((σ + τ : ℝ) : ℂ)) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) σ) g) :=
    isNonnegReal_pW (isNonnegReal_fA_ofReal wA haNR _) (isNonnegReal_localRankinSelbergIntegrand_t W σ)
  have lt : ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ =
      ENNReal.ofReal (aστ * β) := by
    rw [lintegral_congr fun g => target_eq LD hWK a σ τ g, fA_adI_cpow_eq_fA_add, ← ofReal_integral_norm_eq_lintegral_enorm iτ]
    congr 1
    have := congrArg Complex.re ((integral_eq_ofReal_integral_norm_of_isNonnegReal NRτ).symm.trans (by rw [eτ, A_eq]))
    simp only [Complex.ofReal_re] at this
    rw [this]
    simp [β, Complex.mul_re]; ring
  have hH : (σ - 1) * (aσ * β) = (H σ).re / σ := by
    have hJ := H1 σ hσ'
    rw [eJ σ hσ', e0, A_eq] at hJ
    have hre : (H σ).re = σ * ((σ - 1) * (aσ * β)) := by
      rw [hJ]; simp [Complex.mul_re, β]; ring
    rw [hre]; field_simp
  have hHb : (σ - 1) * (aσ * β) ≤ MH := by
    rw [hH]
    have h1 : ‖H σ‖ ≤ MH := hMH σ ⟨hσ.le, hσ2⟩
    have : (H σ).re / σ ≤ ‖H σ‖ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Complex.re_le_norm (H σ), norm_nonneg (H σ)]
    linarith
  rw [lt, ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt β 0 with hβ | hβ
  · have : (σ - 1) * (aστ * β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos aστ0 hβ)
    exact this.trans (mul_nonneg (le_max_right _ _) MH0)
  · have h2 : aστ ≤ max M 0 * aσ := hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) aσ0)
    calc (σ - 1) * (aστ * β) ≤ (σ - 1) * (max M 0 * aσ * β) := by
          gcongr
      _ = max M 0 * ((σ - 1) * (aσ * β)) := by ring
      _ ≤ max M 0 * MH := mul_le_mul_of_nonneg_left hHb (le_max_right _ _)

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def bt (r : ℝ) : ℝ := Real.smoothTransition (2 - 2 * r)
theorem zero_le_bt (r : ℝ) : 0 ≤ bt r := Real.smoothTransition.nonneg _
theorem bt_zero_eq_one : bt 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
theorem bt_eq_zero_of_one_le {r : ℝ} (h : 1 ≤ r) : bt r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem contDiff_bt : ContDiff ℝ ∞ bt :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
def NormSqAtComplexPlace (w : CP K) (y : ArchimedeanRowVector K (Fin n)) : ℝ := ∑ i, ‖(y i).2 w‖ ^ 2
def NormSqAwayFromComplexPlace (w : CP K) (y : ArchimedeanRowVector K (Fin n)) : ℝ :=
  ∑ i, (∑ v, ‖(y i).1 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).2 v‖ ^ 2)
theorem c1 (i : Fin n) (v : RP K) : ContDiff ℝ ∞ (fun y : ArchimedeanRowVector K (Fin n) => (y i).1 v) :=
  ((ContinuousLinearMap.proj v : (RP K → ℝ) →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.proj i : ArchimedeanRowVector K (Fin n) →L[ℝ] _))).contDiff
theorem c2 (i : Fin n) (v : CP K) : ContDiff ℝ ∞ (fun y : ArchimedeanRowVector K (Fin n) => (y i).2 v) :=
  ((ContinuousLinearMap.proj v : (CP K → ℂ) →L[ℝ] ℂ).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.proj i : ArchimedeanRowVector K (Fin n) →L[ℝ] _))).contDiff
theorem contDiff_normSqAtComplexPlace (w : CP K) : ContDiff ℝ ∞ (NormSqAtComplexPlace (n := n) w) :=
  ContDiff.sum fun i _ => (c2 i w).norm_sq ℝ
theorem contDiff_normSqAwayFromComplexPlace (w : CP K) : ContDiff ℝ ∞ (NormSqAwayFromComplexPlace (n := n) w) :=
  ContDiff.sum fun i _ => (ContDiff.sum fun v _ => (c1 i v).norm_sq ℝ).add (ContDiff.sum fun v _ => (c2 i v).norm_sq ℝ)
def a0 (w : CP K) (y : ArchimedeanRowVector K (Fin n)) : ℂ := ((bt (NormSqAtComplexPlace w y) * bt (NormSqAwayFromComplexPlace w y) : ℝ) : ℂ)
theorem a0_c (w : CP K) : ContDiff ℝ ∞ (a0 (n := n) w) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_bt.comp (contDiff_normSqAtComplexPlace w)).mul (contDiff_bt.comp (contDiff_normSqAwayFromComplexPlace w)))
theorem norm_le_one_of_normSq_complexPlace_lt_one {y : ArchimedeanRowVector K (Fin n)} (w : CP K) (hA : NormSqAtComplexPlace w y < 1) (hB : NormSqAwayFromComplexPlace w y < 1) : ‖y‖ ≤ 1 := by
  have nB : ∀ i, 0 ≤ ∑ v, ‖(y i).1 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).2 v‖ ^ 2 := fun i =>
    add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have hi : ∑ v, ‖(y i).1 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).2 v‖ ^ 2 ≤ NormSqAwayFromComplexPlace w y :=
    Finset.single_le_sum (f := fun i => ∑ v, ‖(y i).1 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).2 v‖ ^ 2)
      (fun i _ => nB i) (Finset.mem_univ i)
  have h1 : 0 ≤ ∑ v, ‖(y i).1 v‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ v ∈ Finset.univ.erase w, ‖(y i).2 v‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_)
  · have : ‖(y i).1 v‖ ^ 2 ≤ ∑ v, ‖(y i).1 v‖ ^ 2 :=
      Finset.single_le_sum (f := fun v => ‖(y i).1 v‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ v)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
  · by_cases hv : v = w
    · subst hv
      have : ‖(y i).2 v‖ ^ 2 ≤ NormSqAtComplexPlace v y :=
        Finset.single_le_sum (f := fun i => ‖(y i).2 v‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
    · have : ‖(y i).2 v‖ ^ 2 ≤ ∑ v ∈ Finset.univ.erase w, ‖(y i).2 v‖ ^ 2 :=
        Finset.single_le_sum (f := fun v => ‖(y i).2 v‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
theorem a0_sup (w : CP K) : HasCompactSupport (a0 (n := n) w) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ArchimedeanRowVector K (Fin n)) 1) fun y hy => ?_
  have : ¬ (NormSqAtComplexPlace w y < 1 ∧ NormSqAwayFromComplexPlace w y < 1) := fun h => hy (by simpa using norm_le_one_of_normSq_complexPlace_lt_one w h.1 h.2)
  rcases not_and_or.1 this with h | h
  · simp [a0, bt_eq_zero_of_one_le (not_lt.1 h)]
  · simp [a0, bt_eq_zero_of_one_le (not_lt.1 h)]
abbrev finiteIntegralIndicator (n : ℕ) (K : Type) [Field K] [NumberField K] : (Fin n → FiniteAdeles₄ K) → ℂ := RankinSelbergTheory.EqualRankIntegral.PhF fun v => SymplecticTransfer.integralVectorIndicator n v
theorem bF_eq_zero_or_eq_one (x : Fin n → FiniteAdeles₄ K) : finiteIntegralIndicator n K x = 0 ∨ finiteIntegralIndicator n K x = 1 :=
  finprod_induction (p := fun c : ℂ => c = 0 ∨ c = 1) (Or.inr rfl)
    (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp)
    (fun v => by simp only [SymplecticTransfer.integralVectorIndicator]; split_ifs <;> simp)
theorem bF_apply_zero : finiteIntegralIndicator n K 0 = 1 := by
  have : ∀ v, SymplecticTransfer.integralVectorIndicator n v (fun i => ev v ((0 : Fin n → FiniteAdeles₄ K) i)) = 1 := fun v => by
    have e : (fun i => ev v ((0 : Fin n → FiniteAdeles₄ K) i)) = 0 := by ext; simp
    rw [e]; exact if_pos (by simp)
  simp only [finiteIntegralIndicator, RankinSelbergTheory.EqualRankIntegral.PhF, this, finprod_one]
theorem admOne : AdmΦ (K := K) (n := n) fun v => SymplecticTransfer.integralVectorIndicator n v :=
  ⟨fun v => SymplecticTransfer.integralIndicator_mem_schwartzBruhat, Eventually.of_forall fun v => rfl⟩

theorem goodPhi (hn : 0 < n) (w : CP K) :
    ∃ a : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ, (∀ y, (a y).im = 0 ∧ 0 ≤ (a y).re) ∧ a 0 = 1 ∧
      RankinSelbergTheory.H.GoodΦ w (RankinSelbergTheory.pureTensor₃ a (RankinSelbergTheory.EqualRankIntegral.PhF fun v => SymplecticTransfer.integralVectorIndicator n v)) := by
  let a : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ := (a0_sup w).toSchwartzMap (a0_c w)
  have ha : ∀ y, a y = ((bt (NormSqAtComplexPlace w y) * bt (NormSqAwayFromComplexPlace w y) : ℝ) : ℂ) := fun _ => rfl
  have hSB : RapidDecayWithFourier (pureTensor₃ a (finiteIntegralIndicator n K)) := D.sb_of_schwartzBruhat_tensor a (D.isLocalBruhatFamily_of_admissible admOne).finiteSchwartzBruhat_prod₂
  let Φ' : AdelicRowVector K (Fin n) → ℝ := fun x => bt (NormSqAwayFromComplexPlace w (inf x)) * (finiteIntegralIndicator n K (fin x)).re
  have hre : ∀ x, 0 ≤ (finiteIntegralIndicator n K x).re ∧ finiteIntegralIndicator n K x = (((finiteIntegralIndicator n K x).re : ℝ) : ℂ) := fun x => by
    rcases bF_eq_zero_or_eq_one x with h | h <;> rw [h] <;> simp
  have hΦ : ∀ x, pureTensor₃ a (finiteIntegralIndicator n K) x = ((bt (RankinSelbergTheory.H.nw w x) * Φ' x : ℝ) : ℂ) := fun x => by
    have e : RankinSelbergTheory.H.nw w x = NormSqAtComplexPlace w (inf x) := rfl
    show a (inf x) * finiteIntegralIndicator n K (fin x) = _
    rw [ha, (hre (fin x)).2, e]
    simp only [Φ']
    push_cast
    simp only [mul_assoc]
  have hΦ'0 : ∀ x, 0 ≤ Φ' x := fun x => mul_nonneg (zero_le_bt _) (hre _).1
  have hpos : ∀ x, ((pureTensor₃ a (finiteIntegralIndicator n K) x).im = 0 ∧ 0 ≤ (pureTensor₃ a (finiteIntegralIndicator n K) x).re) := fun x => by
    rw [hΦ]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_nonneg (zero_le_bt _) (hΦ'0 x)⟩
  have hΦ'm : Measurable Φ' := by
    have c1 : Continuous fun x : AdelicRowVector K (Fin n) => NormSqAwayFromComplexPlace w (inf x) := (contDiff_normSqAwayFromComplexPlace w).continuous.comp RankinSelbergTheory.inf_cont
    have c2 : Continuous fun x : AdelicRowVector K (Fin n) => (finiteIntegralIndicator n K (fin x)).re :=
      Complex.continuous_re.comp ((D.isLocalBruhatFamily_of_admissible admOne).finiteSchwartzBruhat_prod₂.1.continuous.comp RankinSelbergTheory.fin_cont)
    exact ((contDiff_bt.continuous.comp c1).mul c2).measurable
  have a00 : a 0 = 1 := by
    rw [ha]; simp [NormSqAtComplexPlace, NormSqAwayFromComplexPlace, bt_zero_eq_one]
  refine ⟨a, fun y => ?_, a00, hSB, hpos, ?_, bt, Φ', contDiff_bt.continuous.measurable, hΦ'm, zero_le_bt, hΦ'0, ?_, hΦ⟩
  · rw [ha]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_nonneg (zero_le_bt _) (zero_le_bt _)⟩
  · have hi : Integrable (fun x => (pureTensor₃ a (finiteIntegralIndicator n K) x).re) (μV K (Fin n)) := hSB.1.int.re
    have hc : Continuous fun x => (pureTensor₃ a (finiteIntegralIndicator n K) x).re := Complex.continuous_re.comp hSB.1.1
    have e : FT (pureTensor₃ a (finiteIntegralIndicator n K)) 0 = ((∫ x, (pureTensor₃ a (finiteIntegralIndicator n K) x).re ∂μV K (Fin n) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show pureTensor₃ a (finiteIntegralIndicator n K) x * LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K (x ⬝ᵥ 0) = _
      rw [dotProduct_zero, AddChar.map_zero_eq_one, mul_one]
      exact Complex.ext (by simp) (by simpa using (hpos x).1)
    have h0 : pureTensor₃ a (finiteIntegralIndicator n K) (0 : AdelicRowVector K (Fin n)) = 1 := by
      show a (inf 0) * finiteIntegralIndicator n K (fin 0) = 1
      have e1 : inf (0 : AdelicRowVector K (Fin n)) = 0 := rfl
      have e2 : fin (0 : AdelicRowVector K (Fin n)) = 0 := rfl
      rw [e1, e2, a00, bF_apply_zero, one_mul]
    have hp : 0 < ∫ x, (pureTensor₃ a (finiteIntegralIndicator n K) x).re ∂μV K (Fin n) := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).2) hi]
      refine (isOpen_compl_singleton.preimage hc).measure_pos _ ⟨0, ?_⟩
      simp [h0]
    rw [e]
    exact_mod_cast hp.ne'
  · intro x x' h
    have e1 : fin x = fin x' := funext fun i => (h i).2.2
    have e2 : NormSqAwayFromComplexPlace w (inf x) = NormSqAwayFromComplexPlace w (inf x') := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      · show ∑ v, ‖(x i).1.1 v‖ ^ 2 = ∑ v, ‖(x' i).1.1 v‖ ^ 2
        rw [(h i).1]
      · exact Finset.sum_congr rfl fun v hv => by
          show ‖(x i).1.2 v‖ ^ 2 = ‖(x' i).1.2 v‖ ^ 2
          rw [(h i).2.1 v (Finset.ne_of_mem_erase hv)]
    simp only [Φ', e1, e2]
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification SymplecticTransfer LocalHarmonicAnalysis.NumberFieldFlath

theorem nsq {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] (x : C(X, ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ x‖ ^ 2 = ∫ k, ‖x k‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have h : (fun a => ⟪(ContinuousMap.toLp (E := ℂ) 2 μ ℂ x : X → ℂ) a, (ContinuousMap.toLp (E := ℂ) 2 μ ℂ x : X → ℂ) a⟫_ℂ)
      =ᵐ[μ] fun a => ((‖x a‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ x] with a ha
    rw [ha, inner_self_eq_norm_sq_to_K]; simp
  rw [integral_congr_ae h, integral_complex_ofReal]; simp

theorem maj {X H : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [Group H] (j : X → H) (e : X) (he : j e = 1) (f : H → ℂ) (hc : ∀ g, Continuous fun k => f (g * j k))
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (range fun k => SymplecticTransfer.rt (j k) f))) :
    ∃ C : ℝ, ∀ g, ‖f g‖ ^ 2 ≤ C * ∫ k, ‖f (g * j k)‖ ^ 2 ∂μ := by
  set V := Submodule.span ℂ (range fun k => SymplecticTransfer.rt (j k) f) with hV
  let T : Module.Dual ℂ V →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun l k => l ⟨SymplecticTransfer.rt (j k) f, Submodule.subset_span ⟨k, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev : H → Module.Dual ℂ V := fun g => (LinearMap.proj g).comp V.subtype
  let F : H → C(X, ℂ) := fun g => ⟨fun k => f (g * j k), hc g⟩
  let co : C(X, ℂ) →ₗ[ℂ] (X → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  have hco : Function.Injective co := DFunLike.coe_injective
  let W : Submodule ℂ C(X, ℂ) := Submodule.span ℂ (range F)
  have hle : W.map co ≤ LinearMap.range T := by
    rw [Submodule.map_span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨ev g, rfl⟩
  have : FiniteDimensional ℂ (W.map co) := Submodule.finiteDimensional_of_le hle
  have : FiniteDimensional ℂ W := Module.Finite.equiv (Submodule.equivMapOfInjective co hco W).symm
  let u : W →ₗ[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap.comp W.subtype
  have hu : LinearMap.ker u = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (ContinuousMap.toLp_injective μ).comp Subtype.val_injective
  obtain ⟨C, hC0, hC⟩ := LinearMap.exists_antilipschitzWith u hu
  refine ⟨(C : ℝ) ^ 2, fun g => ?_⟩
  have hm : F g ∈ W := Submodule.subset_span ⟨g, rfl⟩
  have h1 := hC.le_mul_dist (⟨F g, hm⟩ : W) 0
  have h2 : ‖F g‖ ≤ C * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ (F g)‖ := by
    have e1 : dist (⟨F g, hm⟩ : W) 0 = ‖F g‖ := by rw [dist_zero_right]; rfl
    have e2 : dist (u ⟨F g, hm⟩) (u 0) = ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ (F g)‖ := by
      rw [map_zero, dist_zero_right]; rfl
    rw [e1, e2] at h1; exact h1
  have h3 : ‖f g‖ ≤ ‖F g‖ := by
    have e3 : F g e = f g := by
      show f (g * j e) = f g
      rw [he, mul_one]
    rw [← e3]; exact (F g).norm_coe_le_norm e
  have h4 := nsq μ (F g)
  calc ‖f g‖ ^ 2 ≤ ((C : ℝ) * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ (F g)‖) ^ 2 := by
        gcongr; exact h3.trans h2
    _ = (C : ℝ) ^ 2 * ∫ k, ‖f (g * j k)‖ ^ 2 ∂μ := by
        rw [mul_pow, h4]; rfl

open LocalHarmonicAnalysis.Lr in
theorem kFiniteMajorantComplexPlace_holds : RankinSelbergTheory.H.KFiniteMajorantComplexPlace := by
  intro K _ _ n w f hf hF
  have : SecondCountableTopology (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) := inferInstance
  refine maj (LocalHarmonicAnalysis.Lr.hm (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n)) (fun k => jC w k.1) 1 (by simp) f
    (fun g => hf.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp continuous_subtype_val))) ?_
  have : (range fun k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => SymplecticTransfer.rt (jC w k.1) f) = (fun k => SymplecticTransfer.rt k f) '' ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) := by
    ext x; simp [LocalHarmonicAnalysis.Lr.MaximalCompactGL]
  rw [this]; exact hF
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralBound

theorem psiConv : H.PsiConv := fun K _ _ n π w hn u => by
  obtain ⟨a, ha, -, hg⟩ := WhittakerEstimates.goodPhi hn w
  exact ⟨_, hg, fun μ DN hμ hDN φ hφ =>
    ZetaIntegralConvergence₂.psiConv_one Main.conjugateRankinSelbergEntire₂ Main.facEx A2.decay Eu.euler hn u a ha hμ hDN hφ⟩

end RankinSelbergTheory.ZetaIntegralBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ComplexConjugate InnerProductSpace Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.H.R
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section
open AutomorphicRepresentationsGL
open WhittakerEstimates hiding NormSqAtComplexPlace NormSqAwayFromComplexPlace contDiff_normSqAtComplexPlace contDiff_normSqAwayFromComplexPlace a0 a0_c norm_le_one_of_normSq_complexPlace_lt_one a0_sup goodPhi kFiniteMajorantComplexPlace_holds
def NormSqAtRealPlace (w : AutomorphicRepresentationsGL.RP K) (y : ArchimedeanRowVector K (Fin n)) : ℝ := ∑ i, ‖(y i).1 w‖ ^ 2
def NormSqAwayFromRealPlace (w : AutomorphicRepresentationsGL.RP K) (y : ArchimedeanRowVector K (Fin n)) : ℝ :=
  ∑ i, (∑ v, ‖(y i).2 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).1 v‖ ^ 2)
theorem contDiff_normSqAtRealPlace (w : AutomorphicRepresentationsGL.RP K) : ContDiff ℝ ∞ (NormSqAtRealPlace (n := n) w) :=
  ContDiff.sum fun i _ => (WhittakerEstimates.c1 i w).norm_sq ℝ
theorem contDiff_normSqAwayFromRealPlace (w : AutomorphicRepresentationsGL.RP K) : ContDiff ℝ ∞ (NormSqAwayFromRealPlace (n := n) w) :=
  ContDiff.sum fun i _ => (ContDiff.sum fun v _ => (c2 i v).norm_sq ℝ).add (ContDiff.sum fun v _ => (WhittakerEstimates.c1 i v).norm_sq ℝ)
def a0 (w : AutomorphicRepresentationsGL.RP K) (y : ArchimedeanRowVector K (Fin n)) : ℂ := ((bt (NormSqAtRealPlace w y) * bt (NormSqAwayFromRealPlace w y) : ℝ) : ℂ)
theorem a0_c (w : AutomorphicRepresentationsGL.RP K) : ContDiff ℝ ∞ (a0 (n := n) w) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_bt.comp (contDiff_normSqAtRealPlace w)).mul (contDiff_bt.comp (contDiff_normSqAwayFromRealPlace w)))
theorem norm_le_one_of_normSq_realPlace_lt_one {y : ArchimedeanRowVector K (Fin n)} (w : AutomorphicRepresentationsGL.RP K) (hA : NormSqAtRealPlace w y < 1) (hB : NormSqAwayFromRealPlace w y < 1) : ‖y‖ ≤ 1 := by
  have nB : ∀ i, 0 ≤ ∑ v, ‖(y i).2 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).1 v‖ ^ 2 := fun i =>
    add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have hi : ∑ v, ‖(y i).2 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).1 v‖ ^ 2 ≤ NormSqAwayFromRealPlace w y :=
    Finset.single_le_sum (f := fun i => ∑ v, ‖(y i).2 v‖ ^ 2 + ∑ v ∈ Finset.univ.erase w, ‖(y i).1 v‖ ^ 2)
      (fun i _ => nB i) (Finset.mem_univ i)
  have h1 : 0 ≤ ∑ v, ‖(y i).2 v‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ v ∈ Finset.univ.erase w, ‖(y i).1 v‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  refine max_le_iff.2 (And.symm ⟨((pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_),
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_)⟩)
  · have : ‖(y i).2 v‖ ^ 2 ≤ ∑ v, ‖(y i).2 v‖ ^ 2 :=
      Finset.single_le_sum (f := fun v => ‖(y i).2 v‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ v)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
  · by_cases hv : v = w
    · subst hv
      have : ‖(y i).1 v‖ ^ 2 ≤ NormSqAtRealPlace v y :=
        Finset.single_le_sum (f := fun i => ‖(y i).1 v‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
    · have : ‖(y i).1 v‖ ^ 2 ≤ ∑ v ∈ Finset.univ.erase w, ‖(y i).1 v‖ ^ 2 :=
        Finset.single_le_sum (f := fun v => ‖(y i).1 v‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
theorem a0_sup (w : AutomorphicRepresentationsGL.RP K) : HasCompactSupport (a0 (n := n) w) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ArchimedeanRowVector K (Fin n)) 1) fun y hy => ?_
  have : ¬ (NormSqAtRealPlace w y < 1 ∧ NormSqAwayFromRealPlace w y < 1) := fun h => hy (by simpa using norm_le_one_of_normSq_realPlace_lt_one w h.1 h.2)
  rcases not_and_or.1 this with h | h
  · simp [a0, bt_eq_zero_of_one_le (not_lt.1 h)]
  · simp [a0, bt_eq_zero_of_one_le (not_lt.1 h)]
theorem goodPhi (hn : 0 < n) (w : AutomorphicRepresentationsGL.RP K) :
    ∃ a : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ, (∀ y, (a y).im = 0 ∧ 0 ≤ (a y).re) ∧ a 0 = 1 ∧
      GoodΦ w (RankinSelbergTheory.pureTensor₃ a (RankinSelbergTheory.EqualRankIntegral.PhF fun v => SymplecticTransfer.integralVectorIndicator n v)) := by
  let a : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ := (a0_sup w).toSchwartzMap (a0_c w)
  have ha : ∀ y, a y = ((bt (NormSqAtRealPlace w y) * bt (NormSqAwayFromRealPlace w y) : ℝ) : ℂ) := fun _ => rfl
  have hSB : RapidDecayWithFourier (pureTensor₃ a (finiteIntegralIndicator n K)) := D.sb_of_schwartzBruhat_tensor a (D.isLocalBruhatFamily_of_admissible admOne).finiteSchwartzBruhat_prod₂
  let Φ' : AdelicRowVector K (Fin n) → ℝ := fun x => bt (NormSqAwayFromRealPlace w (inf x)) * (finiteIntegralIndicator n K (fin x)).re
  have hre : ∀ x, 0 ≤ (finiteIntegralIndicator n K x).re ∧ finiteIntegralIndicator n K x = (((finiteIntegralIndicator n K x).re : ℝ) : ℂ) := fun x => by
    rcases bF_eq_zero_or_eq_one x with h | h <;> rw [h] <;> simp
  have hΦ : ∀ x, pureTensor₃ a (finiteIntegralIndicator n K) x = ((bt (nw w x ^ 2) * Φ' x : ℝ) : ℂ) := fun x => by
    have e : nw w x ^ 2 = NormSqAtRealPlace w (inf x) := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
    show a (inf x) * finiteIntegralIndicator n K (fin x) = _
    rw [ha, (hre (fin x)).2, e]
    simp only [Φ']
    push_cast
    simp only [mul_assoc]
  have hΦ'0 : ∀ x, 0 ≤ Φ' x := fun x => mul_nonneg (zero_le_bt _) (hre _).1
  have hpos : ∀ x, ((pureTensor₃ a (finiteIntegralIndicator n K) x).im = 0 ∧ 0 ≤ (pureTensor₃ a (finiteIntegralIndicator n K) x).re) := fun x => by
    rw [hΦ]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_nonneg (zero_le_bt _) (hΦ'0 x)⟩
  have hΦ'm : Measurable Φ' := by
    have c1 : Continuous fun x : AdelicRowVector K (Fin n) => NormSqAwayFromRealPlace w (inf x) := (contDiff_normSqAwayFromRealPlace w).continuous.comp RankinSelbergTheory.inf_cont
    have c2 : Continuous fun x : AdelicRowVector K (Fin n) => (finiteIntegralIndicator n K (fin x)).re :=
      Complex.continuous_re.comp ((D.isLocalBruhatFamily_of_admissible admOne).finiteSchwartzBruhat_prod₂.1.continuous.comp RankinSelbergTheory.fin_cont)
    exact ((contDiff_bt.continuous.comp c1).mul c2).measurable
  have a00 : a 0 = 1 := by
    rw [ha]; simp [NormSqAtRealPlace, NormSqAwayFromRealPlace, bt_zero_eq_one]
  refine ⟨a, fun y => ?_, a00, hSB, hpos, ?_, fun r => bt (r ^ 2), Φ', contDiff_bt.continuous.measurable.comp (by fun_prop), hΦ'm, fun _ => zero_le_bt _, hΦ'0, ?_, hΦ⟩
  · rw [ha]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_nonneg (zero_le_bt _) (zero_le_bt _)⟩
  · have hi : Integrable (fun x => (pureTensor₃ a (finiteIntegralIndicator n K) x).re) (μV K (Fin n)) := hSB.1.int.re
    have hc : Continuous fun x => (pureTensor₃ a (finiteIntegralIndicator n K) x).re := Complex.continuous_re.comp hSB.1.1
    have e : FT (pureTensor₃ a (finiteIntegralIndicator n K)) 0 = ((∫ x, (pureTensor₃ a (finiteIntegralIndicator n K) x).re ∂μV K (Fin n) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show pureTensor₃ a (finiteIntegralIndicator n K) x * LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K (x ⬝ᵥ 0) = _
      rw [dotProduct_zero, AddChar.map_zero_eq_one, mul_one]
      exact Complex.ext (by simp) (by simpa using (hpos x).1)
    have h0 : pureTensor₃ a (finiteIntegralIndicator n K) (0 : AdelicRowVector K (Fin n)) = 1 := by
      show a (inf 0) * finiteIntegralIndicator n K (fin 0) = 1
      have e1 : inf (0 : AdelicRowVector K (Fin n)) = 0 := rfl
      have e2 : fin (0 : AdelicRowVector K (Fin n)) = 0 := rfl
      rw [e1, e2, a00, bF_apply_zero, one_mul]
    have hp : 0 < ∫ x, (pureTensor₃ a (finiteIntegralIndicator n K) x).re ∂μV K (Fin n) := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).2) hi]
      refine (isOpen_compl_singleton.preimage hc).measure_pos _ ⟨0, ?_⟩
      simp [h0]
    rw [e]
    exact_mod_cast hp.ne'
  · intro x x' h
    have e1 : fin x = fin x' := funext fun i => (h i).2.2
    have e2 : NormSqAwayFromRealPlace w (inf x) = NormSqAwayFromRealPlace w (inf x') := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      · show ∑ v, ‖(x i).1.2 v‖ ^ 2 = ∑ v, ‖(x' i).1.2 v‖ ^ 2
        rw [(h i).1]
      · exact Finset.sum_congr rfl fun v hv => by
          show ‖(x i).1.1 v‖ ^ 2 = ‖(x' i).1.1 v‖ ^ 2
          rw [(h i).2.1 v (Finset.ne_of_mem_erase hv)]
    simp only [Φ', e1, e2]
theorem psiConv : PsiConv := fun K _ _ n π w hn u => by
  obtain ⟨a, ha, -, hg⟩ := goodPhi hn w
  exact ⟨_, hg, fun μ DN hμ hDN φ hφ =>
    ZetaIntegralConvergence₂.psiConv_one Main.conjugateRankinSelbergEntire₂ Main.facEx A2.decay Eu.euler hn u a ha hμ hDN hφ⟩
open AutomorphicRepresentationsGL.BadulescuRenardClassification SymplecticTransfer LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr in
theorem kFiniteMajorantRealPlace_holds : KFiniteMajorantRealPlace := by
  intro K _ _ n w f hf hF
  have : SecondCountableTopology (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) := inferInstance
  refine WhittakerEstimates.maj (LocalHarmonicAnalysis.Lr.hm (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n)) (fun k => jR w k.1) 1 (by simp) f
    (fun g => hf.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp continuous_subtype_val))) ?_
  have : (range fun k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n => SymplecticTransfer.rt (jR w k.1) f) = (fun k => SymplecticTransfer.rt k f) '' ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) := by
    ext x; simp [LocalHarmonicAnalysis.Lr.MaximalCompactGL]
  rw [this]; exact hF
end
open scoped Matrix.Norms.Operator
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ EisensteinContinuation.N WhittakerModels
open CuspidalMatrixCoefficients hiding ex_T coefSpan
theorem ex_T {j0 : GL (Fin n) ℝ →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) ℝ} (P : InfinitePlaceEmbedding₂ j0 p) (E : URep (ArchimedeanGL₃ K n))
    (A : URep (GL (Fin n) ℝ)) (h : BoundedIntertwiners A (ur E) j0 ≠ ⊥) : ∃ T ∈ BoundedIntertwiners A (ur E) j0, ∃ c : ℂ, c ≠ 0 ∧
      (∀ u u', ⟪T u, T u'⟫_ℂ = c * ⟪u, u'⟫_ℂ) ∧ ∀ u ∈ KFiniteVectorSpace A, GlobalFlathSymplectic.IsKFiniteVector₂ (ur E) (ArchimedeanMaximalCompactGL K n) (T u) := by
  obtain ⟨B, Φ, a, b⟩ := multiplicitySpaceIrreducible_holds (H := ArchimedeanGL₃ K n) _ p.ker j0 p.ker.subtype ⟨P.cj, continuous_subtype_val,
    fun x y => P.cm x y.1 y.2, fun g => ⟨p g, ⟨(j0 (p g))⁻¹ * g, by simp [MonoidHom.mem_ker, P.pj]⟩, by simp⟩⟩ E A h
  have cl : IsClosed (p.ker : Set (ArchimedeanGL₃ K n)) := isClosed_singleton.preimage P.cp
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup cl
  obtain ⟨x, x0, kx⟩ := GlobalFlathSymplectic.ex_kf B ((ArchimedeanMaximalCompactGL K n).subgroupOf p.ker)
    (cl.isClosedEmbedding_subtypeVal.isCompact_preimage (archimedeanMatrixGroup K n).cpt)
  refine ⟨_, (Φ x).2, _, inner_self_ne_zero.2 x0, b x x, fun u hu => GlobalFlathSymplectic.IsKFiniteVector₂.mono (kf_mul (ur E)
    (A := j0 '' UnitaryMaximalCompact ℝ (Fin n)) (B := Subtype.val '' ((ArchimedeanMaximalCompactGL K n).subgroupOf p.ker : Set p.ker)) ?_ ?_ ?_) fun k hk => ?_⟩
  · rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩; exact P.cm y z.1 z.2
  · exact GlobalFlathSymplectic.IsKFiniteVector₂.map (π := ur A) hu (Φ x).1.toLinearMap (by rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, ((Φ x).2 k u).symm⟩)
  · exact GlobalFlathSymplectic.IsKFiniteVector₂.map (π := ur B) (π' := ur E) kx ⟨⟨fun y => (Φ y).1 u, fun y z => by simp⟩, fun c y => by simp⟩
      (by rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, (a k x u).symm⟩)
  · exact ⟨j0 (p k), ⟨_, P.k2 k hk, rfl⟩, (j0 (p k))⁻¹ * k, ⟨⟨(j0 (p k))⁻¹ * k, by simp [MonoidHom.mem_ker, P.pj]⟩,
      Subgroup.mem_subgroupOf.2 (mul_mem (inv_mem (P.k1 _ (P.k2 k hk))) hk), rfl⟩, by simp⟩
set_option maxHeartbeats 1000000 in
theorem coefSpan (sc : ScOf) : CoefSpan := by
  intro K _ _ n π w D h A μ₁ D₁ hn hu hμ₁ hD₁ hA u ku v kv
  let ν : Measure (ArchimedeanGL₃ K n) := Measure.haar
  obtain ⟨d, s0, W, M, μ, D0, hμ, hD, l2⟩ := exists_inner_eq_petersson_integral hn hu true ν
  obtain ⟨c0, hc0⟩ := l2_eq (π := π) hμ hμ₁ hD hD₁
  obtain ⟨E1, hE⟩ := exists_JS_ne_bot d s0
  obtain ⟨T, hT, c, c1, c2, kT⟩ := ex_T (plR w) E1 A (hom_E D h d s0 hE hA)
  obtain ⟨a, ta, ha⟩ := fix_test ν E1 (fun i => T (if i then u else v)) fun i => kT _ (by cases i <;> assumption)
  have := E1.nontriv
  obtain ⟨x1, hx⟩ := exists_ne (0 : E1.E)
  obtain ⟨b0, tb, x0⟩ := ex_t (ν := ν) hx
  obtain ⟨κ, a0, t0, n0⟩ := M.nz hn hE x0
  have hΛ := M.wf E1 κ
  have F := M.fac sc hn hu (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  obtain ⟨μ', _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE d s0) μ' ca).2 E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨l, l0, hl⟩ := M.core hr sc hn hu hE hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 _ t0
  obtain ⟨-, g2⟩ := fin_fac (b := true) P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by
    simpa only [inv_one, one_mul] using w0 y 1 k
  obtain ⟨W0, p, q⟩ := ex_one (b := true) (π := π) fun v => C4.ψt v ▸ C4.gw (facEx sc) hn hu v
  obtain ⟨y, hy⟩ := g2 W0 p
  have y0 : ip y y ≠ 0 := fun z => by
    have := P.pd.1 y (by rintro rfl; simpa [q] using hy 1)
    rw [z] at this; exact lt_irrefl _ this
  have key : ∀ i : Bool, ∃ φ : π.1, d.i φ = y.1 (T (if i then u else v)) ∧ H.HasProductWhittakerFunction π φ.1 ∧
      IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) φ.1 := fun i => by
    have kx := kT (if i then u else v) (by cases i <;> assumption)
    obtain ⟨Φ, f1, -, f2, f3⟩ := hl a (T (if i then u else v)) ta
    have e := (f1 y).trans (congrArg y.1 (ha i))
    refine ⟨Φ y, e, ⟨(Φ y).2, f2 (.inr kx) y, _, W0, (F.2 a _ ta).1, p,
      funext fun g => (f3 y g.1 g.2).trans (congrArg _ (hy g.2))⟩, ?_⟩
    have : FiniteDimensional ℂ _ := kx
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => E1.ρ k (T (if i then u else v))) ''
      (ArchimedeanMaximalCompactGL K n : Set _))).map (π.1.subtype ∘ₗ rp ∘ₗ y.1.toLinearMap)) (Submodule.span_le.2 ?_)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨_, (plR w).k1 k hk, rfl⟩, ?_⟩
    exact congrArg Subtype.val ((congrArg rp ((y.2.1 _ _).trans ((congrArg _ e.symm).trans (M.eqv _ _).symm))).trans (hr _))
  obtain ⟨φ', e', p', f'⟩ := key true
  obtain ⟨φ, e, p1, f1⟩ := key false
  refine ⟨1, fun _ => (ip y y * c)⁻¹ * c0, fun _ => φ.1, fun _ => φ'.1, fun _ => ⟨Submodule.subset_span p1,
    Submodule.subset_span p', p1.2.1, p'.2.1, f1, f'⟩, fun g => ?_⟩
  have z := (l2 ⟨_, π.rinv (jR w g) _ φ.2⟩ φ').trans (hc0 _ (π.rinv (jR w g) _ φ.2) _ φ'.2)
  rw [M.eqv, e, e'] at z
  have z2 : (tE d s0).ρ (jR w g) (y.1 (T v)) = y.1 (T (A.ρ g v)) := ((congrArg y.1 (hT g v)).trans (y.2.1 _ _)).symm
  simp only [if_true, Bool.false_eq_true, if_false] at z
  rw [z2, P.inner_eq, c2] at z
  rw [Fin.sum_univ_one, mul_assoc]
  exact ((eq_inv_mul_iff_mul_eq₀ (mul_ne_zero y0 c1)).2 ((mul_assoc _ _ _).trans z))
end RankinSelbergTheory.H.R
end
end
