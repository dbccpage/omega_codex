import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.Statements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GenericDualIntegral
open LocalIntegrandEulerProduct hiding tI
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem wt_eq (w : ArchimedeanGL₃ K n → ℂ) : wt w = fun h => w (LocalIntegrandEulerProduct.tI h) := rfl
theorem gauge_const_mul_mul_adI_cpow {ν : Measure (ArchimedeanGL₃ K n)} {A : ArchimedeanGL₃ K n → ℂ} {x : ℕ → ℝ} (h : ArchimedeanWhittakerTheory.IsGaugeIntegrable ν A fun r => x r) (c : ℂ) (e : ℝ) :
    ArchimedeanWhittakerTheory.IsGaugeIntegrable ν (fun g => c * A g * (adI g : ℂ) ^ (-(e : ℂ))) fun r => (x r + e : ℝ) := by
  refine ⟨(measurable_const.mul h.1).mul (cpow_cont _).measurable, fun r σ hσ H a b d => ?_⟩
  refine ((h.2 r (σ - e) (by have := EReal.coe_lt_coe_iff.1 hσ; exact EReal.coe_lt_coe_iff.2 (by linarith)) H a b d).const_mul
    ‖c‖).congr (.of_forall fun g => ?_)
  have p : 0 < adI g := RankinSelbergTheory.ad_pos _
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos p, Real.rpow_sub p, Complex.neg_re, Complex.ofReal_re,
    Real.rpow_neg p.le]
  ring
theorem ht_cont : Continuous (ArchimedeanWhittakerTheory.ht : ArchimedeanGL₃ K n → ℝ) := by
  have c : Continuous (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (CP K) n).emb.continuous
  exact (continuous_const.add c.norm).add (c.comp continuous_inv).norm
theorem gauge_bot_of_support_subset_unipotent_mul {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {Ω : Set (ArchimedeanGL₃ K n)} (hΩ : IsCompact Ω) {f : ArchimedeanGL₃ K n → ℂ} (fc : Continuous f)
    (fN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖) (fs : ∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) :
    ArchimedeanWhittakerTheory.IsGaugeIntegrable ν f fun _ => ⊥ := by
  refine ⟨fc.measurable, fun r σ _ H a b d => ?_⟩
  obtain ⟨M, hM⟩ := hΩ.exists_bound_of_continuousOn (f := fun g => ArchimedeanWhittakerTheory.ht g ^ r) (ht_cont.pow r).continuousOn
  have I := int_sat hΩ (((L1.sec K n).2 ν hν).1 Ω hΩ) (g := fun g => f g * (adI g : ℂ) ^ (σ : ℂ)) (fc.mul (cpow_cont _))
    (fun u hu x => by rw [norm_mul, norm_mul, fN u hu, archimedeanAbsDet_unipotent_mul hu]) fun x e => by
      obtain ⟨u, hu, ρ, hρ, r, -⟩ := fs x (left_ne_zero_of_mul e); exact ⟨u, hu, ρ, hρ, r⟩
  refine (I.norm.const_mul M).mono' ((fc.norm.measurable.mul a).mul (continuous_archimedeanAbsDet₂.measurable.pow_const σ)).aestronglyMeasurable
    (.of_forall fun g => ?_)
  have p : 0 < adI g := RankinSelbergTheory.ad_pos _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (d g).1) (Real.rpow_pos_of_pos p _).le), norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos p, Complex.ofReal_re]
  by_cases z : f g = 0
  · simp [z]
  obtain ⟨u, hu, ρ, hρ, e, -⟩ := fs g z
  have : H g ≤ M := by rw [e, b u hu]; exact (d ρ).2.trans ((le_abs_self _).trans (hM ρ hρ))
  rw [mul_comm ‖f g‖, mul_assoc]
  exact mul_le_mul_of_nonneg_right this (by positivity)
theorem base_B {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {Ω : Set (ArchimedeanGL₃ K n)} (hΩ : IsCompact Ω)
    (hΩa : ∀ x ∈ Ω, 1 / 2 ≤ adI x ∧ adI x ≤ 2) {f w₀ : ArchimedeanGL₃ K n → ℂ} (fc : Continuous f) (f1 : f 1 = 1)
    (fN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) = cb false u * f x) (fs : ∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ)
    (wc : Continuous w₀) (wN : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant false w₀) {β κ : ℂ} (hβ : β ≠ 0) (hκ : κ ≠ 0) (hb : ∀ x ∈ Ω, 1 / 2 ≤ (wt w₀ x / β).re) (e : ℝ) :
    let B := fun g => κ * f g * (adI g : ℂ) ^ (-(e : ℂ))
    ArchimedeanWhittakerTheory.IsGaugeIntegrable ν B (fun _ => ⊥) ∧ ArchimedeanWhittakerTheory.ArchimedeanZetaIntegral ν B (wt w₀) ≠ 0 ∧ ∀ w, Continuous w → ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant false w → Differentiable ℂ (ArchimedeanWhittakerTheory.ArchimedeanZetaIntegral ν B (wt w)) := by
  intro B
  have fN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖ := fun u hu x => by rw [fN u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have fb : ∀ w, ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant false w → ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * wt w (u * x) = f x * wt w x := fun w wN u hu x => by
    simp only [wt_eq]
    rw [fN u hu, tI_mul₂, wN _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
    linear_combination (f x * w (LocalIntegrandEulerProduct.tI x)) * archimedeanCharacter_true_mul_false u
  have z : ∀ w, ArchimedeanWhittakerTheory.ArchimedeanZetaIntegral ν B w = fun s : ℂ => ∫ x, f x * κ * w x * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν := fun w => funext fun s =>
    integral_congr_ae (.of_forall fun x => by
      simp only [B, sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (RankinSelbergTheory.ad_pos ((x, 1) : G K n)).ne' : (adI x : ℂ) ≠ 0)]
      ring)
  have hsat : ∀ h, f h ≠ 0 → h ∈ sat' Ω := fun h e => by
    obtain ⟨u, hu, ρ, hρ, r, -⟩ := fs h e; exact ⟨u, hu, ρ, hρ, r⟩
  refine ⟨?_, fun z0 => ?_, fun w wc wN => ?_⟩
  · have := gauge_bot_of_support_subset_unipotent_mul hν hΩ fc fN' fs
    refine ⟨(measurable_const.mul fc.measurable).mul (cpow_cont _).measurable, fun r σ _ H a b d => ?_⟩
    refine ((this.2 r (σ - e) (EReal.bot_lt_coe _) H a b d).const_mul ‖κ‖).congr (.of_forall fun g => ?_)
    have p : 0 < adI g := RankinSelbergTheory.ad_pos _
    simp only [B, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos p, Real.rpow_sub p, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_neg p.le]
    ring
  · obtain ⟨s, hs⟩ := (dualPsi L1.sec hν hΩ hΩa fc (wc.comp continuous_archimedeanDualInvolution) f1 fN' (fb w₀ wN) fs hβ hκ hb e).2
    exact hs (congrFun ((z _).symm.trans z0) s)
  · rw [z]
    refine differentiable_integral_mul_archimedeanAbsDet_cpow (g := fun h => f h * κ * wt w h) (int_sat hΩ (((L1.sec K n).2 ν hν).1 Ω hΩ)
      ((fc.mul continuous_const).mul (wc.comp continuous_archimedeanDualInvolution)) (fun u hu x => ?_) fun x e =>
        hsat x (left_ne_zero_of_mul (left_ne_zero_of_mul e))) (fun h e => ?_) e
    · rw [show f (u * x) * κ * wt w (u * x) = f x * κ * wt w x by linear_combination κ * fb w wN u hu x]
    · obtain ⟨u, hu, ρ, hρ, rfl, -⟩ := fs h (left_ne_zero_of_mul (left_ne_zero_of_mul e)); rw [archimedeanAbsDet_unipotent_mul hu]; exact hΩa ρ hρ
theorem AutomorphicWithWhittakerFactorisation.wt' {φ' : G K n → ℂ} {w' W'} (h : AutomorphicWithWhittakerFactorisation φ' w' W') (g) :
    PartialWhittakerCoefficient (χb K true) 1 (ti φ') g = PartialWhittakerCoefficient (χb K false) 1 φ' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT g) := by
  simpa [χb, inv_inv, RankinSelbergTheory.L2.LongWeylElement₂] using RankinSelbergTheory.L2.whittakerCoeff_inverseTranspose (χ := χb K false) h.au (C2.ps_b false) g
theorem uniformDualIntegralLowerRank_of_unfolding_of_gauge (hU : ArchimedeanWhittakerTheory.UnfoldingModerateGrowth) (hG : WhittakerGaugeLowerRank) : UniformDualIntegralLowerRank := by
  have hK := A1.kirillovDualProductForm_holds
  have hF := Main.facEx
  have hI := Core0.globalIntegralEntire₂
  have hX := RootExchange₂.exch
  have hE := Eu.euler
  intro K _ _ m n π w₀ hn hnm hu wc₀ wN₀ wJ
  obtain ⟨j, rfl⟩ : ∃ j, m = n + 1 + j := ⟨m - n - 1, by omega⟩
  have hl : n ≤ n + 1 + j := by omega
  obtain ⟨-, -, w, wc, w1, wN, wF⟩ := hF K (n + 1 + j) π true (by omega) hu
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨D, hD⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 n
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨ν, hν⟩ := (L1.sec K n).1
  obtain ⟨c, c0, hEc⟩ := euler_ex hE hμ hDN hν
  let l : Measure (Fin j → AdelicRowVector K (Fin n)) := Measure.addHaar
  let lI : Measure (Fin j → Fin n → ArchimedeanCompletionProduct K) := Measure.addHaar
  have hlh : l.IsAddHaarMeasure := inferInstance
  have hlI : lI.IsAddHaarMeasure := inferInstance
  obtain ⟨c₁, c₁0, hEA⟩ := L1.eulerA K n j l lI hlh hlI
  obtain ⟨c₂, c₂0, hXc⟩ := hX K n j true l hn hlh
  set β : ℂ := w₀ (LocalIntegrandEulerProduct.tI 1) with hβd
  have hβ : β ≠ 0 := by rw [hβd, archimedeanDualInvolution_one]; exact wJ
  have bc : Continuous fun h => w₀ (LocalIntegrandEulerProduct.tI h) := wc₀.comp continuous_archimedeanDualInvolution
  have Uo : IsOpen {h : ArchimedeanGL₃ K n | 1 / 2 < (w₀ (LocalIntegrandEulerProduct.tI h) / β).re ∧ 1 / 2 < adI h ∧ adI h < 2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (bc.div_const β))).inter
      ((isOpen_lt continuous_const continuous_archimedeanAbsDet₂).inter (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const))
  obtain ⟨Ω, hΩ, h1, hΩU⟩ := exists_compact_subset Uo (x := 1)
    ⟨by rw [div_self hβ]; norm_num, by simp [archimedeanAbsDet_one]; norm_num, by simp [archimedeanAbsDet_one]⟩
  obtain ⟨f, Θ, T, fc, f1, fN, fs, Θc, Θs, Θ0, Θ1, gT, hwk⟩ := hK K n j false Ω (mem_interior_iff_mem_nhds.1 h1)
  let Sd : ℂ := ∏ᶠ v : Pl K, ((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ)
  have hSd : Sd ≠ 0 := sd_ne
  have hIθ : (∫ x, (Θ x : ℂ) ∂lI) ≠ 0 := by
    rw [integral_complex_ofReal]
    refine Complex.ofReal_ne_zero.2 (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero Θc Θs Θ0
      (x := 0) (by rw [Θ1]; norm_num)).ne'
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℂ, Kc = c₁ * (∫ x, (Θ x : ℂ) ∂lI) * Sd⁻¹ := ⟨_, rfl⟩
  have Kc0 : Kc ≠ 0 := hKc ▸ mul_ne_zero (mul_ne_zero (by exact_mod_cast c₁0.ne') hIθ) (inv_ne_zero hSd)
  obtain ⟨e, he⟩ : ∃ e : ℝ, (e : ℂ) = (((n + 1 + j : ℕ) : ℂ) - n) / 2 := ⟨(((n + 1 + j : ℕ) : ℝ) - n) / 2, by push_cast; rfl⟩
  have bB := base_B hν hΩ (fun h hh => ⟨(hΩU hh).2.1.le, (hΩU hh).2.2.le⟩) fc f1 fN fs wc₀ wN₀ hβ (κ := c₂ * c * Kc)
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast c₂0.ne') (by exact_mod_cast c0.ne')) Kc0) (fun x hx => (hΩU hx).1.le) e
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = (LocalIntegrandEulerProduct.tI (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1)⁻¹ := ⟨_, rfl⟩
  have wt1 : w (LocalIntegrandEulerProduct.tI (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1 * g₀) = 1 := by rw [hg₀, mul_inv_cancel, w1]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ArchimedeanGL₃ K n → ℂ, a₀ = fun x => T (fun y => w (LocalIntegrandEulerProduct.tI (y * (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1) * g₀))
    (LocalIntegrandEulerProduct.tI (archimedeanEmbedding hl x) * ((rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n))⁻¹).1) := ⟨_, rfl⟩
  obtain ⟨hloc₁, hs₁, -⟩ := hF K (n + 1 + j) π true (by omega) hu
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ArchimedeanWhittakerTheory.IsGaugeIntegrable ν a₀ fun r => x r := by
    obtain ⟨W, hW, W1⟩ := CuspidalMatrixCoefficients.ex_one (b := true) (π := π) fun v => C4.ψt v ▸ C4.gw hF (by omega) hu v
    obtain ⟨φ₀, -, hφ₀, e₀⟩ := wF π hu hs₁ W hW
    obtain ⟨ψ₀, φ, -, hφ, -, -, e₄⟩ := dualPair_fun L2.inv gT hφ₀ e₀ hl g₀
    simpa [e₄, pW, W1, ha₀] using hG K _ n hnm ν φ hn hν hφ
  refine ⟨ν, _, _, _, ⟨gauge_const_mul_mul_adI_cpow hx c e, bB⟩, fun W φ' w' W' hW hA => ?_⟩
  have wc' := hA.wc
  have wN' := hA.wN
  have bc : Continuous fun h => w' (LocalIntegrandEulerProduct.tI h) := wc'.comp continuous_archimedeanDualInvolution
  have fb : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * w' (LocalIntegrandEulerProduct.tI (u * x)) = f x * w' (LocalIntegrandEulerProduct.tI x) := fun u hu x => by
    rw [fN u hu, tI_mul₂, wN' _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
    linear_combination (f x * w' (LocalIntegrandEulerProduct.tI x)) * archimedeanCharacter_true_mul_false u
  have zi : ∀ (κ : ℂ) (A w : ArchimedeanGL₃ K n → ℂ) s, ArchimedeanWhittakerTheory.ArchimedeanZetaIntegral ν (fun g => κ * A g * (adI g : ℂ) ^ (-(e : ℂ))) w s =
      κ * ∫ x, A x * w x * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν := fun κ A w s => by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (RankinSelbergTheory.ad_pos ((x, 1) : G K n)).ne' : (adI x : ℂ) ≠ 0)]
      ring)
  have hg := fun v => GW_psi_of_generic_true (hloc₁ v).1 (hloc₁ v).2.2
  have D₀ : LocalFamilyData psi 0 W W' := ⟨by omega, fun v => ⟨_, hg v, by simpa [ψb] using hW.1 v⟩, hA.cont, hA.eqv, hA.ae,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram, eventually_isSphericalEquivariant_of_admissible hW⟩
  have D₁ := localFamilyData_dual (j := j) (by omega) hg hW hA.cont hA.eqv hA.ae
  obtain ⟨φ₀, -, hφ₀, e₀⟩ := wF π hu hs₁ W hW
  obtain ⟨ψ₀, φ, hψ₀, hφ, e₂, e₅, e₄⟩ := dualPair_fun L2.inv gT hφ₀ e₀ hl g₀
  obtain ⟨r, B', mg⟩ := hA.mg
  obtain ⟨U, Uo', Uf⟩ := hφ.lev
  obtain ⟨k, C, hC⟩ := hI K n (n + 1 + j) hnm true U μ D r 0 0 hn Uo' hμ hD
  obtain ⟨B, hB⟩ := hφ.bd k
  have hdiff := (hC φ B φ' B' hφ Uf hB hA.au mg).1
  have val : ∀ (h : G K n) (x : Fin j → AdelicRowVector K (Fin n)), PartialWhittakerCoefficient (χb K false) 1 (lift T ψ₀) (adelicBlockElement (n + 1 + j) h x) =
      f h.1 * ((Θ fun a b => (x a b).1 : ℂ) * ∏ᶠ v, SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))
        (blk (n + 1 + j) (cp v h.2) fun a b => ev v (x a b).2)) := fun h x => by
    rw [show adelicBlockElement (n + 1 + j) h x = (archimedeanBlockElement _ h.1 fun a b => (x a b).1, (adelicBlockElement (n + 1 + j) h x).2) from
      Prod.ext (RankinSelbergTheory.RootExchange₂.fst_adelicBlockElement hl h x) rfl, hwk ψ₀ hψ₀, e₂, pW]
    simp only [one_mul, wt1]
    rw [mul_assoc]
    congr 2
    exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_block_eq_blk hl]
  obtain ⟨Ωx, hΩx, hΩx0⟩ := D₁.x_cpt Θs
  obtain ⟨φ₁, hφ₁, v₁, v₂⟩ := hXc φ hφ ⟨Ωx, hΩx, fun h x hx => by
    simp only [Bool.not_true]; rw [e₅, val, hΩx0 x hx h.2, mul_zero]⟩
  have w₁ : ∀ h : G K n, PartialWhittakerCoefficient (χb K false) 1 φ₁ (em hl h) =
      (f h.1 * Kc) * ∏ᶠ v, NormalisedUnipotentIntegral j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) v (cp v h.2) := fun h => by
    have := v₁ h
    simp only [Bool.not_true] at this
    rw [this, e₅]
    simp only [val]
    rw [integral_const_mul, D₁.x_int hEA Θc Θs h.2, D₁.finprod_normalisedUnipotentIntegral h.2, hKc]
    field_simp
    rfl
  obtain ⟨x₁, hx₁⟩ := hU K n _ true φ' r B' hn hA.au mg hnm μ D DN hμ hD hDN φ hφ
  obtain ⟨x₂, hx₂⟩ := hU K n _ false _ r B' hn (EqualRankIntegral.isBoundedAutomorphic_inverseTranspose hA.au) (EqualRankIntegral.hasModerateGrowth_inverseTranspose mg) hnm μ D DN hμ hD hDN φ₁ hφ₁
  have hjj : n + 1 + j - n - 1 = j := by omega
  rw [hjj]
  refine ⟨fun s => GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' s, max x₁ x₂, hdiff, fun s hs => ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨hi, he1⟩ := hx₁ s (lt_of_le_of_lt (le_max_left _ _) hs)
    rw [← he] at hi he1
    have key : ∀ h, PartialWhittakerCoefficient (χb K true) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !true) 1 φ' h * ((ad h : ℝ) : ℂ) ^ (s - e) =
        pW (fun x => a₀ x * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) (LocalIntegrand 0 W W' s) h := fun h => by
      rw [he, ← D₀.global_integrand_eq_pureTensor_localIntegrand s a₀ w' h, Bool.not_true, hA.wk, e₄, pW, pW, RankinSelbergTheory.RootExchange₂.fst_em, finprod_em_eq_finprod_XF_zero D₀ hl h, ha₀]
    have hc : (∀ v, LocalIntegrand 0 W W' s v ≠ 0) → Continuous (fun x => a₀ x * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) ∧
        ∀ u, IsArchimedeanUnitriangular u → ∀ g, a₀ (u * g) * w' (u * g) * ((adI (u * g) : ℝ) : ℂ) ^ (s - e) =
          a₀ g * w' g * ((adI g : ℝ) : ℂ) ^ (s - e) := fun hne => by
      obtain ⟨pt, hpt⟩ := ne_pt D₀ hl hW.2 hne
      obtain ⟨ac, aN⟩ := continuous_equivariant_comp_archimedeanEmbedding hφ e₄ hl ⟨pt, hpt⟩
      rw [ha₀]
      refine ⟨(ac.mul wc').mul (cpow_cont _), fun u hu x => ?_⟩
      simp only [archimedeanAbsDet_unipotent_mul hu]
      rw [aN u hu, wN' u hu]
      linear_combination ((T (fun y => w (LocalIntegrandEulerProduct.tI (y * (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1) * g₀))
        (LocalIntegrandEulerProduct.tI (archimedeanEmbedding hl x) * ((rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n))⁻¹).1)) * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) * archimedeanCharacter_true_mul_false u
    have ee := D₀.euler' hEc s hc (hi.congr (ae_of_all _ key)) a ha
    refine he1.trans ?_
    rw [integral_congr_ae (ae_of_all _ key), ee, zi]
    simp
  · obtain ⟨hi2, he2⟩ := hx₂ s (lt_of_le_of_lt (le_max_right _ _) hs)
    rw [← he] at hi2 he2
    have key2 : ∀ h, PartialWhittakerCoefficient (χb K false) 1 φ₁ (em hnm.le h) * PartialWhittakerCoefficient (χb K !false) 1 (ti φ') h * ((ad h : ℝ) : ℂ) ^ (s - e) =
        pW (fun x => f x * Kc * w' (LocalIntegrandEulerProduct.tI x) * ((adI x : ℝ) : ℂ) ^ (s - e))
          (LocalIntegrand j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (fun v => tilde (W' v)) s) h := fun h => by
      have pj : pW w' W' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT h) = w' (LocalIntegrandEulerProduct.tI h.1) * ∏ᶠ v, tilde (W' v) (cp v h.2) := pW_Jg_mul_iT w' W' h
      rw [he, ← D₁.global_integrand_eq_pureTensor_localIntegrand s (fun x => f x * Kc) (fun x => w' (LocalIntegrandEulerProduct.tI x)) h, w₁, Bool.not_false, hA.wt', hA.wk, pj]
    have hc2 : (∀ v, LocalIntegrand j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (fun v => tilde (W' v)) s v ≠ 0) →
        Continuous (fun x => f x * Kc * w' (LocalIntegrandEulerProduct.tI x) * ((adI x : ℝ) : ℂ) ^ (s - e)) ∧
        ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) * Kc * w' (LocalIntegrandEulerProduct.tI (u * g)) * ((adI (u * g) : ℝ) : ℂ) ^ (s - e) =
          f g * Kc * w' (LocalIntegrandEulerProduct.tI g) * ((adI g : ℝ) : ℂ) ^ (s - e) := fun _ => by
      refine ⟨((fc.mul continuous_const).mul bc).mul (cpow_cont _), fun u hu x => ?_⟩
      simp only [archimedeanAbsDet_unipotent_mul hu]
      linear_combination (Kc * ((adI x : ℝ) : ℂ) ^ (s - e)) * fb u hu x
    have ea := D₁.euler' hEc s hc2 (hi2.congr (ae_of_all _ key2)) a ha
    have v₂' : ∀ h : G K n, PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hl (iT h)) =
        c₂ * ((ad h : ℝ) : ℂ) ^ (-(j : ℂ)) * PartialWhittakerCoefficient (χb K false) (n + 1) φ₁ (em hl h) := fun h => by
      simpa only [Bool.not_true] using v₂ h
    show GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' (1 - s) = _
    rw [globalIntegral_functional_equation hμ hD hl hφ hA.au v₂' s, he2, integral_congr_ae (ae_of_all _ key2), ea, zi]
    simp only [wt_eq, mul_right_comm _ Kc, integral_mul_const, Pi.one_apply]
    ring
end RankinSelbergTheory.GenericDualIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GenericDualIntegral
open EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one continuous_archimedeanAbsDet₂ norm_archimedeanCharacter archimedeanCharacter_true_mul_false cpow_cont archimedeanAbsDet_unipotent_mul tI archimedeanDualInvolution_one continuous_archimedeanDualInvolution tI_mul₂ star_archimedean_unipotent cb_false_starA_eq_cb_true)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem partialWhittakerCoefficient_kernel_eq_integral {U : Subgroup (GF K n)} {φy a z} (k : Ker U φy a z) (hn : 0 < n) (b : Bool) (g : G K n) :
    PartialWhittakerCoefficient (χb K b) 1 (AK' φy a) g = ∫ y, PartialWhittakerCoefficient (χb K b) 1 (φy y) g * a y (inf (lr g)) ∂μI K (Fin n) := by
  have hχ := L2.ps_χb (K := K) b
  obtain ⟨-, -, ν1, Kc, hKc, hEK⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (n := n) (F := K) 1
  have : IsFiniteMeasure ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1)) := ⟨by simp [ν1]⟩
  obtain ⟨α, N, hα⟩ := k.ab 0
  obtain ⟨β, hβ⟩ := k.sem 0 (N + (Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1))
  have lrV : ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1, lr (u.1.1 * g) = lr g := fun u => C2.apply_VV_mul_of_nInv (C2.lr_N hn) u g
  simp only [PartialWhittakerCoefficient, AK', lrV, ← integral_mul_const]
  refine (integral_integral_swap ?_).trans (integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun u => by ring)))
  refine Integrable.mono' (g := fun p => β * α * (1 + ‖p.2‖) ^ (-((Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 : ℕ) : ℝ)))
    (((y_int _ (by omega)).const_mul _) |>.comp_snd _) (Continuous.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
  · have c : Continuous fun p : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1 × ArchimedeanRowVector K (Fin n) => p.1.1 := continuous_subtype_val.comp continuous_fst
    exact ((k.joint.comp (continuous_snd.prodMk ((continuous_subtype_val.comp c).mul continuous_const))).mul
      (k.ja.comp (continuous_snd.prodMk continuous_const))).mul
        (Complex.continuous_conj.comp (hχ.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp c)))
  have e1 := norm_le_of_rightDerivativesBounded_zero (hβ p.2) (p.1.1.1 * g)
  have e2 := hα p.2 (inf (lr g))
  simp only [CharP.cast_eq_zero, Real.rpow_zero, mul_one] at e2
  simp only [Function.uncurry, norm_mul, Complex.norm_conj, hχ.nrm, mul_one]
  refine (mul_le_mul e1 e2 (norm_nonneg _) ((norm_nonneg _).trans e1)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (rp p.2)]; congr 2; push_cast; ring
theorem exists_rightInverse_FI_schwartz : ∃ (T : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (κ : ℂ), (∀ a, ArchimedeanFourierTransform₂ (T a) = a) ∧
    ∀ a x, T a x = κ * ArchimedeanFourierTransform₂ (fun t => a (-t)) x := by
  obtain ⟨κ, -, h, -⟩ := D.inv_ex K (Fin n)
  refine ⟨D.FIs ∘L (κ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (.neg ℝ)), κ, fun a => funext fun x => ?_, fun a x => ?_⟩
  · have := h (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (.neg ℝ) a) x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul, ← D.coe_schwartzFourierTransform₂, map_smul]
    rw [← D.coe_schwartzFourierTransform₂, ← D.coe_schwartzFourierTransform₂] at this
    exact this.trans (by simp)
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul, SchwartzMap.smul_apply, D.coe_schwartzFourierTransform₂]; rfl
theorem continuous_FI_param {a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ} (ja : Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => a p.1 p.2)
    (ab : ∀ k : ℕ, ∃ (α : ℝ) (N : ℕ), ∀ y x, ‖a y x‖ * (1 + ‖x‖) ^ (k : ℝ) ≤ α * (1 + ‖y‖) ^ (N : ℝ)) :
    Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => ArchimedeanFourierTransform₂ (fun t => a p.1 (-t)) p.2 := continuous_iff_continuousAt.2 fun q => by
  obtain ⟨α, N, h⟩ := ab (Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1)
  have c : Continuous fun p : (ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n)) × ArchimedeanRowVector K (Fin n) =>
      a p.1.1 (-p.2) * (Circle.exp (2 * Real.pi * LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI (p.2 ⬝ᵥ p.1.2)) : ℂ) :=
    (ja.comp (continuous_fst.fst.prodMk continuous_snd.neg)).mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul ((show Continuous (LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI : ArchimedeanCompletionProduct K → ℝ) by unfold LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI; fun_prop).comp (continuous_snd.dotProduct continuous_fst.snd)))))
  refine continuousAt_of_dominated (bound := fun t => |α| * (2 + ‖q.1‖) ^ (N : ℝ) *
    (1 + ‖t‖) ^ (-((Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 : ℕ) : ℝ))) (.of_forall fun p => (c.comp (Continuous.prodMk_right p)).aestronglyMeasurable)
    ?_ ((y_int _ (by omega)).const_mul _) (.of_forall fun t => (c.comp (Continuous.prodMk_left t)).continuousAt)
  filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖q.1‖))] with p hp
  refine .of_forall fun t => ?_
  rw [norm_mul, Circle.norm_coe, mul_one, Real.rpow_neg (rp t).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (rp t) _)]
  have := h p.1 (-t)
  rw [norm_neg] at this
  exact this.trans (mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (EqualRankIntegral.rp _).le (by linarith) N.cast_nonneg) (by positivity) (abs_nonneg _))
end RankinSelbergTheory.GenericDualIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GenericDualIntegral
open EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one continuous_archimedeanAbsDet₂ norm_archimedeanCharacter archimedeanCharacter_true_mul_false cpow_cont archimedeanAbsDet_unipotent_mul tI archimedeanDualInvolution_one continuous_archimedeanDualInvolution tI_mul₂ star_archimedean_unipotent cb_false_starA_eq_cb_true)
theorem uniformDualIntegralEqualRank_of_unfolding_of_gauge (hU : KernelUnfolding) (hG : WhittakerGaugeEqualRank) : UniformDualIntegralEqualRank := by
  have hKE := A1.kirillovKernelEqualRank_holds
  have hF := Main.facEx
  have hE := Eu.euler
  have hJE := equalRankIntegralModerateGrowth_of_decay A2.decay
  intro K _ _ n π v₀ hn hu vc vN wJ
  have : NeZero n := ⟨hn.ne'⟩
  have p := archimedeanDimension_pos (K := K) (ι := Fin n)
  obtain ⟨hl, hs, w, wc, w1, wN, wF⟩ := hF K n π true hn hu
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨DP, hDP⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 (n - 1)
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨ν, hν⟩ := (L1.sec K n).1
  obtain ⟨c, c0, hEc⟩ := LocalIntegrandEulerProduct.euler_ex hE hμ hDN hν
  obtain ⟨-, μ₁, D₁, hμ₁, hD₁, -⟩ := π.2
  set r₀ : ArchimedeanGL₃ K n := ((L2.LongWeylElement₂ K n).1)⁻¹ with hr₀
  let w₀ : ArchimedeanGL₃ K n → ℂ := fun x => w (x * r₀)
  let wu : ArchimedeanGL₃ K n → ℂ := fun x => w₀ (tI x)
  have wt1 : wu 1 = 1 := by simp only [wu, w₀, archimedeanDualInvolution_one, hr₀, mul_inv_cancel, w1]
  have vt1 : wt v₀ 1 ≠ 0 := by simp only [wt_eq, archimedeanDualInvolution_one]; exact wJ
  have vtc : Continuous (wt v₀) := vc.comp continuous_archimedeanDualInvolution
  have Uo : IsOpen {h : ArchimedeanGL₃ K n | 1 / 2 < (wt v₀ h / wt v₀ 1).re ∧ 1 / 2 < adI h ∧ adI h < 2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (vtc.div_const _))).inter
      ((isOpen_lt continuous_const continuous_archimedeanAbsDet₂).inter (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const))
  obtain ⟨Ω, hΩ, h1, hΩU⟩ := exists_compact_subset Uo (x := 1)
    ⟨by simp [div_self vt1]; norm_num, by simp [archimedeanAbsDet_one]; norm_num, by simp [archimedeanAbsDet_one]⟩
  obtain ⟨f, T, a, fc, f1, fN, fs, Tg, a0, ac, as, Tw, Tb⟩ := hKE K n false hn Ω (mem_interior_iff_mem_nhds.1 h1)
  obtain ⟨𝓖, κ, h𝓖, e𝓖⟩ := exists_rightInverse_FI_schwartz (K := K) (n := n)
  have cS0 := D.cS_ne (K := K) n
  have bB := base_B hν hΩ (fun h hh => ⟨(hΩU hh).2.1.le, (hΩU hh).2.2.le⟩) fc f1 fN fs vc vN vt1 (κ := c * (D.cS K n)⁻¹)
    (mul_ne_zero (by exact_mod_cast c0.ne') (inv_ne_zero cS0)) (fun x hx => (hΩU hx).1.le) 0
  let wy : ArchimedeanRowVector K (Fin n) → ArchimedeanGL₃ K n → ℂ := fun y x => T 0 y wu (tI x)
  let A : ArchimedeanGL₃ K n → ℂ := fun x => ∫ y, wy y x * 𝓖 (a y) (eI x) ∂μI K (Fin n)
  have gs : ∀ k l, ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (𝓖 (a y)) ≤ C * (1 + ‖y‖) ^ N := fun k l => by
    obtain ⟨m', C₄, -, h4⟩ := D.schwartzSeminormsBounded_continuousLinearMap 𝓖 (max k l)
    obtain ⟨C₃, N₃, h3⟩ := exists_seminorm_polynomial_bound as m'
    exact ⟨C₄ * C₃, N₃, fun y => mul_assoc C₄ _ _ ▸ h4 _ _ (h3 y) k (le_max_left _ _) l (le_max_right _ _)⟩
  have gj : Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => 𝓖 (a p.1) p.2 := by
    simp only [e𝓖]; exact continuous_const.mul (continuous_FI_param (a := fun y x => a y x) ac (ab_of as))
  have zi : ∀ (κ : ℂ) (A w : ArchimedeanGL₃ K n → ℂ) s, ArchimedeanWhittakerTheory.ArchimedeanZetaIntegral ν (fun g => κ * A g * (adI g : ℂ) ^ (-((0 : ℝ) : ℂ))) w s =
      κ * ∫ x, A x * w x * ((adI x : ℝ) : ℂ) ^ s ∂ν := fun κ A w s => by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp; ring)
  obtain ⟨z₁, z1, hz₁⟩ := id hu
  have fam : ∀ W, Adm true π W → ∃ (φ₀ : G K n → ℂ) (Uψ Uψ' : Subgroup (GF K n)), IsSmoothBoundedCuspidal (ti φ₀) ∧
      PartialWhittakerCoefficient (χb K false) 1 (ti φ₀) = pW wu (fun v => tilde (W v)) ∧ IsOpen (Uψ : Set (GF K n)) ∧ IsOpen (Uψ' : Set (GF K n)) ∧
      Ker Uψ (fun y => lift (T 0 y) (ti φ₀)) (fun y x => a y x) (-z₁) ∧
      Ker Uψ' (fun y => ti (lift (T 0 y) (ti φ₀))) (fun y x => 𝓖 (a y) x) z₁ ∧
      (∀ y, PartialWhittakerCoefficient (χb K true) 1 (ti (lift (T 0 y) (ti φ₀))) = pW (wy y) W) ∧
      PartialWhittakerCoefficient (χb K true) 1 (AK' (fun y => ti (lift (T 0 y) (ti φ₀))) fun y x => 𝓖 (a y) x) = pW A W := fun W hW => by
    obtain ⟨φ₁, m₁, s₁, e₁⟩ := wF π hu hs W hW
    have s₀ : IsSmoothBoundedCuspidal (SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁) := (L2.inv K n φ₁ s₁).2.2.1 _
    have m₀ : SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁ ∈ π.1 := rightTranslate_mem_cusp_of_absDet_eq_one hz₁ m₁ ad_r0
    have e₀ : PartialWhittakerCoefficient (χb K true) 1 (SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁) = pW w₀ W := LocalIntegrandEulerProduct.partialWhittakerCoefficient_archimedean_translate e₁ r₀
    generalize SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁ = φ₀ at s₀ m₀ e₀
    have sψ : IsSmoothBoundedCuspidal (ti φ₀) := (L2.inv K n φ₀ s₀).1
    have mψ : ti φ₀ ∈ π.dual.1 := comp_inverseTranspose_mem_dual hz₁ m₀ s₀.toAu
    have eψ : PartialWhittakerCoefficient (χb K false) 1 (ti φ₀) = pW wu (fun v => tilde (W v)) := WK_false_ti_eq_pW s₀.toAu e₀
    have sD : ∀ y, IsSmoothBoundedCuspidal (lift (T 0 y) (ti φ₀)) := fun y => (Tg 0 y).sc _ sψ
    have mD : ∀ y, lift (T 0 y) (ti φ₀) ∈ π.dual.1 := fun y => (Tg 0 y).mem π.dual (dual_unit hu) _ mψ sψ
    have eD : ∀ y, PartialWhittakerCoefficient (χb K false) 1 (lift (T 0 y) (ti φ₀)) = pW (T 0 y wu) (fun v => tilde (W v)) := fun y => by
      rw [(Tg 0 y).wk _ _ _ (L2.ps_χb false) sψ, eψ, LocalIntegrandEulerProduct.lift_pureTensor (Tg 0 y).hom]
    have sy : ∀ y, IsSmoothBoundedCuspidal (ti (lift (T 0 y) (ti φ₀))) := fun y => (L2.inv K n _ (sD y)).1
    have my : ∀ y, ti (lift (T 0 y) (ti φ₀)) ∈ π.1 := fun y => by
      have := comp_inverseTranspose_mem_dual (π.cen_dual hz₁) (mD y) (sD y).toAu
      rwa [Cusp.dual_dual] at this
    have ey : ∀ y, PartialWhittakerCoefficient (χb K true) 1 (ti (lift (T 0 y) (ti φ₀))) = pW (wy y) W := fun y => by
      rw [WK_true_ti_eq_pW (sD y).toAu (eD y)]; simp only [LocalIntegrandEulerProduct.tilde_tilde]; rfl
    obtain ⟨Uψ, Uoψ, Ufψ⟩ := sψ.lev
    obtain ⟨Uψ', Uoψ', hUψ'⟩ := exists_open_subgroup_fix_inverseTranspose Uoψ
    have kd : Ker Uψ (fun y => lift (T 0 y) (ti φ₀)) (fun y x => a y x) (-z₁) :=
      ker_of Tg (fun t φ h => (Tw t φ h).1) Tb ac as (dual_unit hu) sψ mψ Ufψ (π.cen_dual hz₁) (by simp [z1]) 0
    have kt : Ker Uψ' (fun y => ti (lift (T 0 y) (ti φ₀))) (fun y x => 𝓖 (a y) x) z₁ :=
      ⟨kd.joint.comp (continuous_fst.prodMk (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_snd)), sy, fun y => hUψ' _ (kd.fix y), fun k M => by
        obtain ⟨C, -, h⟩ := exists_sem_bound_ti (K := K) (n := n) k
        obtain ⟨β, hβ⟩ := kd.sem k M
        exact ⟨C * β, fun y => mul_assoc C _ _ ▸ h _ _ (sD y).sm (hβ y)⟩, z1, fun y => hz₁ _ (my y), gj, ab_of gs⟩
    refine ⟨φ₀, Uψ, Uψ', sψ, eψ, Uoψ, Uoψ', kd, kt, ey, funext fun g => ?_⟩
    rw [partialWhittakerCoefficient_kernel_eq_integral kt hn]
    simp only [ey, pW, A, inf_lr, ← integral_mul_const, mul_right_comm]
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ArchimedeanWhittakerTheory.IsGaugeIntegrable ν A fun r => x r := by
    obtain ⟨W, hW, W1⟩ := CuspidalMatrixCoefficients.ex_one (b := true) (π := π) fun v => C4.ψt v ▸ C4.gw hF hn hu v
    obtain ⟨φ₀, U, U', -, -, -, o, -, kt, -, e⟩ := fam W hW
    simpa [e, pW, W1] using hG K n ν U' _ _ _ hn hν o kt
  refine ⟨ν, _, _, _, ⟨gauge_const_mul_mul_adI_cpow hx c 0, bB⟩, fun W φ' w' W' Φ hW hA hΦ => ?_⟩
  obtain ⟨z, hz⟩ := hA.cen
  have wc' := hA.wc
  have wN' := hA.wN
  let wt' : ArchimedeanGL₃ K n → ℂ := fun x => w' (tI x)
  have wtc' : Continuous wt' := wc'.comp continuous_archimedeanDualInvolution
  have fw : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * wt' (u * x) = f x * wt' x := fun u hu x => by
    simp only [wt', tI_mul₂]; rw [fN u hu, wN' _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]; linear_combination (f x * w' (tI x)) * archimedeanCharacter_true_mul_false u
  obtain ⟨r, B', hg⟩ := hA.mg
  set ρ : ℝ := z.re / nd K (Fin n) with hρ
  set Z : ℂ := z₁ + (z - (nd K (Fin n) : ℂ) * ρ) with hZ
  have e3 : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have Z0 : Z.re = 0 := by
    simp only [hZ, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, z1, hρ]
    field_simp; ring
  set t : ℝ := -Z.im / nd K (Fin n) with ht
  have ez : Z = -(t * Complex.I * nd K (Fin n)) := by
    apply Complex.ext
    · simp [Z0]
    · simp only [ht, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_re]
      field_simp
      ring
  refine ⟨t * Complex.I - ρ, ?_⟩
  obtain ⟨φ₀, Uψ, Uψ', sψ, eψ, Uoψ, Uoψ', kd, kt, ey, eA⟩ := fam W hW
  have sD := kd.sc
  have sy := kt.sc
  have fy := kt.fix
  have cy := kt.cen
  have aφ : Au φ' := hA.au
  have eχ : PartialWhittakerCoefficient (χb K true) 1 (ti φ') = pW wt' (fun v => tilde (W' v)) := funext fun g => by
    rw [hA.wt' g, hA.wk, show (rationalToAdelicGL₄ K (Fin n)) (SymplecticTransfer.Jn n K) = L2.LongWeylElement₂ K n from rfl, LocalIntegrandEulerProduct.pW_Jg_mul_iT]; rfl
  have finiteSchwartzBruhat_prod₂ : D.FiniteSchwartzBruhat (PhF Φ) := (D.isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨Lb, Mb, Lb0, hb⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂
  obtain ⟨Lb', Mb', Lb0', hb'⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂.ft
  obtain ⟨Lt, Lt0, hten⟩ := D.pureTensor_bound_of_seminorms finiteSchwartzBruhat_prod₂
  have hL : 0 < Lt * Lb * Lb' := by positivity
  have hbL : IsBoundedLatticeSupported (PhF Φ) (Lt * Lb * Lb') Mb := tenB_of_dvd hb ⟨Lt * Lb', by ring⟩
  have hbL' : IsBoundedLatticeSupported (Ff (PhF Φ)) (Lt * Lb * Lb') Mb' := tenB_of_dvd hb' ⟨Lt * Lb, by ring⟩
  have FTy : ∀ y, FT (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) = pureTensor₃ (a y) (Ff (PhF Φ)) := fun y => by rw [D.fourier_pure_tensor, h𝓖]
  have bdt : ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a' : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) B, D.SchwartzSeminormsBounded m B a' →
      Bd (Lt * Lb * Lb') k (C * B) (pureTensor₃ a' (PhF Φ)) ∧ Bd (Lt * Lb * Lb') k (C * B) (FT (pureTensor₃ a' (PhF Φ))) := fun k => by
    obtain ⟨m, C, C0, h⟩ := hten k
    exact ⟨m, C, C0, fun a' B hB => ⟨bd_dvd (h a' B hB).1 ⟨Lb * Lb', by ring⟩, bd_dvd (h a' B hB).2 ⟨Lb * Lb', by ring⟩⟩⟩
  have cen'' := tw_cen hz ρ
  have dat : ∀ y, ModerateGrowthDatum Uψ' (Lt * Lb * Lb') (r + ⌈|ρ|⌉₊) (ti (lift (T 0 y) (ti φ₀))) (tw φ' ρ)
      (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) Z :=
    fun y => ⟨sy y, fy y, isBoundedAutomorphic_twist aφ ρ, ⟨B', hasModerateGrowth_twist hg ρ⟩, D.sb_of_schwartzBruhat_tensor _ finiteSchwartzBruhat_prod₂, fun k => by
      obtain ⟨m, C, C0, h⟩ := bdt k
      obtain ⟨B, hB⟩ := D.exists_schwartzSeminormsBounded m (𝓖 (a y))
      exact ⟨C * B, h _ _ hB⟩, Z0, fun τ g => by rw [cy, cen'', hZ, add_mul, Complex.exp_add]; ring⟩
  have hc : ∀ x y, ∃ c k C, ModerateGrowthStripBound μ DP μ₁ D₁ Uψ' (Lt * Lb * Lb') x y c k C (r + ⌈|ρ|⌉₊) := fun x y =>
    exists_moderateGrowthStripBound hJE μ DP μ₁ D₁ _ _ x y _ hn hμ hDP hμ₁ hD₁ Uoψ' hL
  have Hex := fun y => exists_strip_bound_of_moderateGrowth (Q := fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I))
    (A₁ := fun s => (s - t * Complex.I) / nd K (Fin n)) (A₀ := fun s => (s - 1 - t * Complex.I) / nd K (Fin n))
    (by fun_prop) (by fun_prop) (by fun_prop) hc (dat y) (killDual hn ez _ _ _ _ _)
  choose H Hd H1 H2 Hb using Hex
  obtain ⟨σ₁, hσ₁⟩ := hU K n μ DP DN Uψ' _ r hn hμ hDP hDN Uoψ' hL
  obtain ⟨σ₂, hσ₂⟩ := hU K n μ DP DN Uψ _ r hn hμ hDP hDN Uoψ hL
  set rr : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hrr
  have yi : Integrable (fun y : ArchimedeanRowVector K (Fin n) => (1 + ‖y‖) ^ (-(rr : ℝ))) (μI K (Fin n)) := y_int rr (by omega)
  set Q : ℂ → ℂ := fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I) with hQ
  have hmL : ∀ s' : ℂ, s'.re < 0 → Measurable fun y => H y s' := fun s' hs' => by
    have e : (fun y => H y s') = fun y => Q s' * EqualRankIntegral₂ μ DP (lift (T 0 y) (ti φ₀)) (ti (tw φ' ρ)) (pureTensor₃ (a y) (Ff (PhF Φ))) (1 - s') :=
      funext fun y => by rw [H2 y s' hs', comp_inverseTranspose_involutive, FTy]
    rw [e]
    exact (measurable_parametric_setIntegral (kd.continuous_parametric_rankinSelberg_integrand hbL' (isBoundedAutomorphic_inverseTranspose (isBoundedAutomorphic_twist aφ ρ)).cont (1 - s'))).const_mul _
  have hmA : ∀ s', Measurable fun y => H y s' := meas_left Hd hmL
  refine ⟨fun s => ∫ y, H y (s + ρ) ∂μI K (Fin n), max (max σ₁ σ₂) (max (1 - ρ) (1 + ρ)), ?_,
    fun s hs1 => ⟨fun a' ha' => ?_, fun a₀ ha₀ => ?_⟩⟩
  · refine int_ent (H := fun y s => H y (s + ρ)) (fun y => (Hd y).comp (differentiable_id.add_const _))
      (fun s _ => hmA _) fun a b => ?_
    obtain ⟨c', k, C, hJ⟩ := hc (a + ρ) (b + ρ)
    obtain ⟨m, C₂, C₂0, h2⟩ := bdt k
    obtain ⟨m', C₄, C₄0, h4⟩ := D.schwartzSeminormsBounded_continuousLinearMap 𝓖 m
    obtain ⟨C₃, N₃, h3⟩ := exists_seminorm_polynomial_bound as m'
    obtain ⟨C₅, C₅0, h5⟩ := exists_sem_bound_ti (K := K) (n := n) k
    obtain ⟨k', N, C₁, h1⟩ := Tb k (N₃ + rr)
    obtain ⟨B₀, hB₀⟩ := sψ.bd k'
    refine ⟨fun y => |C * (C₅ * (C₁ * B₀)) * B' * (C₂ * (C₄ * C₃))| * (1 + ‖y‖) ^ (-(rr : ℝ)),
      fun s => ‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin n)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin n)‖,
      yi.const_mul _, fun y => by positivity, by fun_prop, fun y s ha hb => ?_⟩
    have hsem := h5 _ _ (sD y).sm (h1 0 y (ti φ₀) B₀ sψ hB₀)
    have hbd := h2 _ _ (h4 _ _ (h3 y))
    have hH := Hb y (a + ρ) (b + ρ) c' k C hJ _ B' _ hsem (hasModerateGrowth_twist hg ρ) hbd.1 hbd.2 (s + ρ) (by simp; linarith) (by simp; linarith)
    refine hH.trans ?_
    have ey : (1 + ‖y‖) ^ (-((N₃ + rr : ℕ) : ℝ)) * (1 + ‖y‖) ^ N₃ = (1 + ‖y‖) ^ (-(rr : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (rp y)]; congr 1; push_cast; ring
    have P0 : 0 ≤ ‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin n)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin n)‖ := by
      positivity
    have e : C * (C₅ * (C₁ * (1 + |(0 : ℝ)|) ^ N * (1 + ‖y‖) ^ (-((N₃ + rr : ℕ) : ℝ)) * B₀)) * B' *
        (C₂ * (C₄ * (C₃ * (1 + ‖y‖) ^ N₃))) *
        (‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin n)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin n)‖) =
        (C * (C₅ * (C₁ * B₀)) * B' * (C₂ * (C₄ * C₃))) * (1 + ‖y‖) ^ (-(rr : ℝ)) *
        (‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin n)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin n)‖) := by
      rw [← ey]; simp only [abs_zero, add_zero, one_pow, mul_one]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (rp y) _).le) P0
  all_goals have q1 : σ₁ < s.re := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hs1)
  all_goals have q2 : σ₂ < s.re := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hs1)
  all_goals have q3 : 1 - ρ < s.re := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs1)
  all_goals have q4 : 1 + ρ < s.re := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs1)
  all_goals have h1W : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => by simpa [ψb] using hW.1 v
  all_goals have gw := fun v => LocalIntegrandEulerProduct.GW_psi_of_generic_true (hl v).1 (hl v).2.2
  · have Dl : EulerProductLocalData psi W W' Φ := ⟨hn, fun v => (gw v).cont (h1W v), hA.cont, fun v => (hΦ.1 v).1.continuous,
      fun v u hu g => RankinSelbergTheory.whittaker_unipotent_mul₅ (h1W v) hu g, hA.eqv, hW.2, hA.ae, hΦ.2⟩
    obtain ⟨hI, heq⟩ := hσ₁ s q1 _ _ z₁ (PhF Φ) Mb φ' B' kt hbL aφ hg true
    have key : ∀ g, PartialWhittakerCoefficient (χb K true) 1 (AK' (fun y => ti (lift (T 0 y) (ti φ₀))) fun y x => 𝓖 (a y) x) g * PartialWhittakerCoefficient (χb K !true) 1 φ' g *
        ρE (PhF Φ) s g = pW (fun x => A x * w' x * 1 * ((adI x : ℝ) : ℂ) ^ s) (LocalRankinSelbergIntegrand W W' Φ s) g := fun g => by
      rw [← Dl.global_integrand_eq_pureTensor_equalRank A w' (fun _ => 1) s g, eA, Bool.not_true, hA.wk]
      simp only [pW, ρE, one_mul]
    have ee := Dl.euler' hEc s (f := fun x => A x * w' x * 1 * ((adI x : ℝ) : ℂ) ^ s) (fun hv => by
      have hW0 : ∀ v, W v ≠ 0 := fun v z => hv v (by funext g; simp [LocalRankinSelbergIntegrand, z])
      obtain ⟨a₁, ha₁⟩ := LocalIntegrandEulerProduct.ex_pt hW.2 hW0
      have Ac : Continuous A := by
        have : A = fun x => PartialWhittakerCoefficient (χb K true) 1 (AK' (fun y => ti (lift (T 0 y) (ti φ₀))) fun y x => 𝓖 (a y) x) (x, a₁) /
            ∏ᶠ v, W v (cp v a₁) := funext fun x => by rw [eA, pW, mul_div_assoc, div_self ha₁, mul_one]
        rw [this]
        exact ((A1.continuous_partialWhittakerCoefficient (L2.ps_χb true) kt.A_cont 1).comp (Continuous.prodMk_left a₁)).div_const _
      refine ⟨((Ac.mul wc').mul continuous_const).mul (cpow_cont _), fun u hu x => ?_⟩
      have : A (u * x) = cb true u * A x := by
        simp only [A, (arch_cont (sy _) (ey _) ha₁).2 u hu, archimedeanLastRow_unipotent_mul hu x hn, mul_assoc, integral_const_mul]
      rw [this, wN' u hu, archimedeanAbsDet_unipotent_mul hu]
      linear_combination (A x * w' x * ((adI x : ℝ) : ℂ) ^ s) * archimedeanCharacter_true_mul_false u) (by simpa only [← funext key] using hI) a' ha'
    have E : ∀ y, H y (s + ρ) = Q (s + ρ) * EqualRankIntegral₂ μ DP (ti (lift (T 0 y) (ti φ₀))) φ' (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) s := fun y => by
      rw [H1 y (s + ρ) (by simp; linarith), JJ_tw_add]
    show ∫ y, H y (s + ρ) ∂μI K (Fin n) = _
    rw [integral_congr_ae (.of_forall E), integral_const_mul, heq, setIntegral_congr_fun₀ hDN.nullMeasurableSet fun g _ => key g,
      ee, zi]
    simp only [hQ, mul_one]
    ring
  · obtain ⟨hI, heq⟩ := hσ₂ s q2 (fun y => lift (T 0 y) (ti φ₀)) (fun y x => a y x) (-z₁) (Ff (PhF Φ)) Mb' (ti φ') B'
      kd hbL' (isBoundedAutomorphic_inverseTranspose aφ) (hasModerateGrowth_inverseTranspose hg) false
    have hatΦ := D.admΦ_hat hΦ
    have Dl' : EulerProductLocalData (fun v => (psi v)⁻¹) (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) :=
      ⟨hn, fun v => LocalIntegrandEulerProduct.tilde_cont ((gw v).cont (h1W v)), fun v => LocalIntegrandEulerProduct.tilde_cont (hA.cont v),
        fun v => (hatΦ.1 v).1.continuous,
        fun v u hu g => LocalIntegrandEulerProduct.tilde_N (ψ := (psi v)⁻¹) (fun u hu g => by rw [inv_inv]; exact RankinSelbergTheory.whittaker_unipotent_mul₅ (h1W v) hu g) u hu g,
        fun v u hu g => by rw [inv_inv]; exact LocalIntegrandEulerProduct.tilde_N (ψ := psi v) (fun u hu g => hA.eqv v u hu g) u hu g,
        LocalIntegrandEulerProduct.aeS_tilde hW.2, LocalIntegrandEulerProduct.aeS_tilde hA.ae, hatΦ.2⟩
    have key : ∀ g, PartialWhittakerCoefficient (χb K false) 1 (AK' (fun y => lift (T 0 y) (ti φ₀)) fun y x => a y x) g * PartialWhittakerCoefficient (χb K !false) 1 (ti φ') g *
        ρE (Ff (PhF Φ)) s g = pW (fun x => f x * wt' x * (D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
          (LocalRankinSelbergIntegrand (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) s) g := fun g => by
      rw [← Dl'.global_integrand_eq_pureTensor_equalRank f wt' (fun _ => (D.cS K n)⁻¹) s g]
      have e1 : PartialWhittakerCoefficient (χb K false) 1 (AK' (fun y => lift (T 0 y) (ti φ₀)) fun y x => a y x) g =
          f g.1 * ((adI g.1 : ℝ) : ℂ) ^ (-(((0 : ℝ) : ℂ) * Complex.I)) * PartialWhittakerCoefficient (χb K false) 1 (ti φ₀) (1, g.2) := (Tw 0 (ti φ₀) sψ).2 g.1 g.2
      have ffe : Ff (PhF Φ) (fin (lr g)) = (D.cS K n)⁻¹ * PhF (fun v => hat (psi v) (Φ v)) (fin (lr g)) := by
        have := D.prod_localFourier_eq_finiteAdelicFourierTransform hΦ (fin (lr g))
        rw [show D.pf (fun v => hat (psi v) (Φ v)) = PhF (fun v => hat (psi v) (Φ v)) from rfl,
          show D.pf Φ = PhF Φ from rfl] at this
        rw [this, ← mul_assoc, inv_mul_cancel₀ cS0, one_mul]
      rw [e1, eψ, Bool.not_false, eχ]
      simp only [ρE, pW, ffe, wt1, one_mul, Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one]
    have hI' : IntegrableOn (pW (fun x => f x * wt' x * (D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
        (LocalRankinSelbergIntegrand (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) s)) DN μ := by
      simpa only [← funext key] using hI
    have e₀ := Dl'.euler' hEc s (f := fun x => f x * wt' x * (D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
      (fun _ => ⟨((fc.mul wtc').mul continuous_const).mul (cpow_cont _), fun u hu x => by
        simp only [archimedeanAbsDet_unipotent_mul hu]; linear_combination ((D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s) * fw u hu x⟩) hI' a₀ ha₀
    have E : ∀ y, H y (1 - s + ρ) = Q (1 - s + ρ) *
        EqualRankIntegral₂ μ DP (lift (T 0 y) (ti φ₀)) (ti φ') (pureTensor₃ (a y) (Ff (PhF Φ))) s := fun y => by
      rw [H2 y (1 - s + ρ) (by simp; linarith), comp_inverseTranspose_involutive, FTy, show 1 - (1 - s + ρ) = s - ρ by ring, JJ_ti_tw_sub]
    show ∫ y, H y (1 - s + ρ) ∂μI K (Fin n) = _
    rw [integral_congr_ae (.of_forall E), integral_const_mul, heq,
      setIntegral_congr_fun₀ hDN.nullMeasurableSet fun g _ => key g, e₀]
    rw [zi]
    simp only [hQ, wt_eq, wt', mul_right_comm _ (D.cS K n)⁻¹, integral_mul_const]
    ring
end RankinSelbergTheory.GenericDualIntegral
end
end
