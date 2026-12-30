import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.MellinHolomorphy
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LaplaceInversion
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
def SmoothWhittakerFactorisation (b : Bool) (π : Cusp K (Fin n)) (w : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ W, Adm b π W → ∃ φ, IsSmoothBoundedCuspidal φ ∧ PartialWhittakerCoefficient (χb K b) 1 φ = pW w W
theorem smoothWhittakerFactorisation_of_fac {b} {π : Cusp K (Fin n)} {w} (h : Fac b π w) : SmoothWhittakerFactorisation b π w := fun W a => let ⟨φ, _, p⟩ := h W a; ⟨φ, p⟩
theorem SmoothWhittakerFactorisation.op {b} {π : Cusp K (Fin n)} {w T} (h : SmoothWhittakerFactorisation b π w) (g : GoodOp T) : SmoothWhittakerFactorisation b π (T w) := fun W a =>
  let ⟨φ, p, q⟩ := h W a; ⟨_, g.sc φ p, by rw [g.wk _ _ _ (L2.ps_χb b) p, q, lift_pureTensor g.hom]⟩
theorem aut_of (hU : CuspidalUnfolding) {π' : Cusp K (Fin n)} (hn : 0 < n) (g : ∀ v, IsIrreducibleGeneric₂ (π'.loc v) (psi v)⁻¹) {w' W'} (h : SmoothWhittakerFactorisation false π' w')
    (a : Adm false π' W') : ∃ φ', Aut' m φ' w' W' := by
  obtain ⟨φ, hφ, e₀⟩ := h W' a
  have hφt := (L2.inv K n _ hφ).1
  have h2 : ∀ v, W' v ∈ Wh (π'.loc v) (psi v)⁻¹ := fun v => by simpa [ψb] using a.1 v
  refine ⟨φ, hφ.toAu, let ⟨B, h⟩ := mg0 hφ; ⟨0, B, h⟩, fun hnm μ D DN hμ hD hDN φ hφ1 => ?_,
    fun hnm μ D DN hμ hD hDN φ hφ1 => ?_, e₀, fun g => ?_, a.2, fun v => (g v).cont (h2 v), fun v u hu g => whittaker_unipotent_mul₅ (h2 v) hu g⟩
  · obtain ⟨x₀, hx⟩ := hU K n m hnm true μ D DN hn hμ hD hDN
    exact ⟨x₀, hx φ _ hφ1 hφ⟩
  · obtain ⟨x₀, hx⟩ := hU K n m hnm false μ D DN hn hμ hD hDN
    exact ⟨x₀, hx φ _ hφ1 hφt⟩
  · simpa only [Bool.not_false] using ((L2.inv K n _ hφ).2.2.2 false g).1
def ArchimedeanIntegrand (h : n ≤ m) (w : ArchimedeanGL₃ K m → ℂ) (w' : ArchimedeanGL₃ K n → ℂ) (s : ℂ) (x : ArchimedeanGL₃ K n) : ℂ :=
  w (archimedeanEmbedding h x) * w' x * ((adI x : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2)
theorem global_integral_eq_arch_mul_euler (hI : GlobalIntegralEntire) (hE : Euler) {π : Cusp K (Fin m)} (hn : 0 < n) (hnm : n < m) (hg : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (psi v))
    {ν} (hν : IsSec ν) : ∃ c : ℝ, 0 < c ∧ ∀ w w', SmoothWhittakerFactorisation true π w → Continuous w' →
      (∀ u, IsArchimedeanUnitriangular u → ∀ g, w' (u * g) = cb false u * w' g) → ∀ W φ' W', Adm true π W → Aut' m φ' w' W' →
      ∃ I, Differentiable ℂ I ∧ ∀ᶠ s in lR, (∀ a, HasProd (fun v => PsiJ (psi v) 0 (W v) (W' v) s) a →
        I s = c * (∫ x, ArchimedeanIntegrand hnm.le w w' s x ∂ν) * a) ∧
        ((∀ v, PsiJ (psi v) 0 (W v) (W' v) s ≠ 0) → Integrable (ArchimedeanIntegrand hnm.le w w' s) ν) := by
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨D, hD⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 n
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨c, c0, hEc⟩ := euler_ex hE hμ hDN hν
  refine ⟨c, c0, fun w w' wF wc' wN' W φ' W' hW hA => ?_⟩
  have D₀ : LocalFamilyData psi 0 W W' := ⟨by omega, fun v => ⟨_, hg v, by simpa [ψb] using hW.1 v⟩, hA.cont, hA.eqv, hA.ae,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram, eventually_isSphericalEquivariant_of_admissible hW⟩
  obtain ⟨φ, hφ, e₄⟩ := wF W hW
  obtain ⟨r, B', mg⟩ := hA.mg
  obtain ⟨U, Uo', Uf⟩ := hφ.lev
  obtain ⟨k, C, hC⟩ := hI K n m hnm true U μ D r 0 0 hn Uo' hμ hD
  obtain ⟨B, hB⟩ := hφ.bd k
  obtain ⟨x₁, hx₁⟩ := hA.u1 hnm μ D DN hμ hD hDN φ hφ
  refine ⟨_, (hC φ B φ' B' hφ Uf hB hA.au mg).1, ev_lR.2 ⟨x₁, fun s hs => ?_⟩⟩
  obtain ⟨hi, he1⟩ := hx₁ s hs
  have key : ∀ h, PartialWhittakerCoefficient (χb K true) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !true) 1 φ' h * ((ad h : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2) =
      pW (ArchimedeanIntegrand hnm.le w w' s) (LocalIntegrand 0 W W' s) h := fun h => by
    refine Eq.trans ?_ (D₀.global_integrand_eq_pureTensor_localIntegrand s (fun x => w (archimedeanEmbedding hnm.le x)) w' h)
    rw [Bool.not_true, hA.wk, e₄, pW, pW, RankinSelbergTheory.RootExchange₂.fst_em, finprod_em_eq_finprod_XF_zero D₀ hnm.le h]
  have hc : (∀ v, LocalIntegrand 0 W W' s v ≠ 0) → Continuous (ArchimedeanIntegrand hnm.le w w' s) ∧
      ∀ u, IsArchimedeanUnitriangular u → ∀ g, ArchimedeanIntegrand hnm.le w w' s (u * g) = ArchimedeanIntegrand hnm.le w w' s g := fun hne => by
    obtain ⟨ac, aN⟩ := continuous_equivariant_comp_archimedeanEmbedding hφ e₄ hnm.le (ne_pt D₀ hnm.le hW.2 hne)
    refine ⟨(ac.mul wc').mul (cpow_cont _), fun u hu x => ?_⟩
    simp only [ArchimedeanIntegrand, archimedeanAbsDet_unipotent_mul hu]
    rw [aN u hu, wN' u hu]
    linear_combination (w (archimedeanEmbedding hnm.le x) * w' x * ((adI x : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2)) * archimedeanCharacter_true_mul_false u
  have hi' := hi.congr (ae_of_all _ key)
  refine ⟨fun a ha => he1.trans (by rw [integral_congr_ae (ae_of_all _ key), D₀.euler' hEc s hc hi' a ha]), fun z => ?_⟩
  by_cases h0 : ArchimedeanIntegrand hnm.le w w' s = 0
  · rw [h0]; exact integrable_zero _ _ _
  have e : ∀ v, LocalIntegrand 0 W W' s v ≠ 0 := fun v e => z v (by rw [← unipotentQuotientIntegral_localIntegrand, e]; simp [intN])
  exact ((hEc _ _ (hc e).1 (hc e).2 (D₀.continuous_localIntegrand s) (fun v u hu g => D₀.localIntegrand_unipotent_mul s v hu g) (D₀.FF_almostEverywhereSpherical s)).1 hi' h0 e).1
theorem dual_global_integral_unfolding (hI : GlobalIntegralEntire) (hX : RootExchange₃) (hE : Euler) {π : Cusp K (Fin (n + 1 + j))} (hn : 0 < n)
    (hg : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (psi v)) {ν} (hν : IsSec ν) {w} (wF : SmoothWhittakerFactorisation true π w) {w' : ArchimedeanGL₃ K n → ℂ} (wc' : Continuous w')
    (wN' : ∀ u, IsArchimedeanUnitriangular u → ∀ g, w' (u * g) = cb false u * w' g) (hβ : w' (tI 1) ≠ 0) {f : ArchimedeanGL₃ K n → ℂ}
    {Θ : (Fin j → Fin n → ArchimedeanCompletionProduct K) → ℝ} (fc : Continuous f) (f1 : f 1 = 1) (fN : ∀ u, IsArchimedeanUnitriangular u → ∀ h, f (u * h) = cb false u * f h)
    (Θc : Continuous Θ) (Θs : HasCompactSupport Θ) (Θ0 : ∀ x, 0 ≤ Θ x) (Θ1 : Θ 0 = 1)
    (hwk : ∀ h x, w (tI (archimedeanBlockElement _ h x * (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1)) = f h * Θ x) : ∃ c c' : ℂ, c ≠ 0 ∧ c' ≠ 0 ∧
    ∀ W φ' W', Adm true π W → Aut' (n + 1 + j) φ' w' W' →
      HasDualCommonContinuation 1 (fun s => c * ∫ x, ArchimedeanIntegrand (by omega) w w' s x ∂ν)
        (fun s => c' * ∫ x, f x * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - (((n + 1 + j : ℕ) : ℂ) - n) / 2) ∂ν)
        (fun v => PsiJ (psi v) 0 (W v) (W' v))
        fun v => PsiJ (psi v) (n + 1 + j - n - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (tilde (W' v)) := by
  have hl : n ≤ n + 1 + j := by omega
  have hnm : n < n + 1 + j := by omega
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨D, hD⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 n
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨c, c0, hEc⟩ := euler_ex hE hμ hDN hν
  let l : Measure (Fin j → AdelicRowVector K (Fin n)) := Measure.addHaar
  let lI : Measure (Fin j → Fin n → ArchimedeanCompletionProduct K) := Measure.addHaar
  have hlh : l.IsAddHaarMeasure := inferInstance
  have hlI : lI.IsAddHaarMeasure := inferInstance
  obtain ⟨c₁, c₁0, hEA⟩ := L1.eulerA K n j l lI hlh hlI
  obtain ⟨c₂, c₂0, hXc⟩ := hX K n j true l hn hlh
  have bc : Continuous fun h => w' (tI h) := wc'.comp continuous_archimedeanDualInvolution
  have fb : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * w' (tI (u * x)) = f x * w' (tI x) := fun u hu x => by
    rw [fN u hu, tI_mul₂, wN' _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
    linear_combination (f x * w' (tI x)) * archimedeanCharacter_true_mul_false u
  let Sd : ℂ := ∏ᶠ v : Pl K, ((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ)
  have hSd : Sd ≠ 0 := sd_ne
  have hIθ : (∫ x, (Θ x : ℂ) ∂lI) ≠ 0 := by
    rw [integral_complex_ofReal]
    refine Complex.ofReal_ne_zero.2 (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero Θc Θs Θ0
      (x := 0) (by rw [Θ1]; norm_num)).ne'
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℂ, Kc = c₁ * (∫ x, (Θ x : ℂ) ∂lI) * Sd⁻¹ := ⟨_, rfl⟩
  have Kc0 : Kc ≠ 0 := hKc ▸ mul_ne_zero (mul_ne_zero (by exact_mod_cast c₁0.ne') hIθ) (inv_ne_zero hSd)
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = (((n + 1 + j : ℕ) : ℂ) - n) / 2 := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ArchimedeanGL₃ K n → ℂ, a₀ = fun x => w (archimedeanEmbedding hl x) := ⟨_, rfl⟩
  refine ⟨c, c₂ * c * Kc, by exact_mod_cast c0.ne', mul_ne_zero (mul_ne_zero (by exact_mod_cast c₂0.ne')
    (by exact_mod_cast c0.ne')) Kc0, fun W φ' W' hW hA => ?_⟩
  suffices HasDualCommonContinuation 1 (fun s => c * ∫ x, a₀ x * w' x * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν)
      (fun s => c₂ * (c * ∫ x, f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν)) (fun v => PsiJ (psi v) 0 (W v) (W' v))
      fun v => PsiJ (psi v) (n + 1 + j - n - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (tilde (W' v)) by
    convert this using 2 with s s
    · simp only [ArchimedeanIntegrand, ha₀, he]
    · rw [mul_assoc, mul_assoc, ← integral_const_mul, he]; congr 3; funext x; ring
  have D₀ : LocalFamilyData psi 0 W W' := ⟨by omega, fun v => ⟨_, hg v, by simpa [ψb] using hW.1 v⟩, hA.cont, hA.eqv, hA.ae,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram, eventually_isSphericalEquivariant_of_admissible hW⟩
  have D₁ := localFamilyData_dual (j := j) (by omega) hg hW hA.cont hA.eqv hA.ae
  obtain ⟨φ, hφ, e₄⟩ := wF W hW
  have e₂ := WK_du_eq_pW L2.inv hφ e₄ hl
  obtain ⟨r, B', mg⟩ := hA.mg
  obtain ⟨U, Uo', Uf⟩ := hφ.lev
  obtain ⟨k, C, hC⟩ := hI K n (n + 1 + j) hnm true U μ D r 0 0 hn Uo' hμ hD
  obtain ⟨B, hB⟩ := hφ.bd k
  have hdiff := (hC φ B φ' B' hφ Uf hB hA.au mg).1
  have val : ∀ (h : G K n) (x : Fin j → AdelicRowVector K (Fin n)), PartialWhittakerCoefficient (χb K false) 1 (du n φ) (adelicBlockElement (n + 1 + j) h x) =
      f h.1 * ((Θ fun a b => (x a b).1 : ℂ) * ∏ᶠ v, SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))
        (blk (n + 1 + j) (cp v h.2) fun a b => ev v (x a b).2)) := fun h x => by
    rw [show adelicBlockElement (n + 1 + j) h x = (archimedeanBlockElement _ h.1 fun a b => (x a b).1, (adelicBlockElement (n + 1 + j) h x).2) from
      Prod.ext (RankinSelbergTheory.RootExchange₂.fst_adelicBlockElement hl h x) rfl, e₂, pW]
    simp only [hwk]
    rw [mul_assoc]
    congr 2
    exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_block_eq_blk hl]
  obtain ⟨Ωx, hΩx, hΩx0⟩ := D₁.x_cpt Θs
  obtain ⟨φ₁, hφ₁, v₁, v₂⟩ := hXc φ hφ ⟨Ωx, hΩx, fun h x hx => by
    simp only [Bool.not_true]; rw [val, hΩx0 x hx h.2, mul_zero]⟩
  have w₁ : ∀ h : G K n, PartialWhittakerCoefficient (χb K false) 1 φ₁ (em hl h) =
      (f h.1 * Kc) * ∏ᶠ v, NormalisedUnipotentIntegral j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) v (cp v h.2) := fun h => by
    have := v₁ h
    simp only [Bool.not_true] at this
    rw [this]
    simp only [val]
    rw [integral_const_mul, D₁.x_int hEA Θc Θs h.2, D₁.finprod_normalisedUnipotentIntegral h.2, hKc]
    field_simp
    rfl
  obtain ⟨x₁, hx₁⟩ := hA.u1 hnm μ D DN hμ hD hDN φ hφ
  obtain ⟨x₂, hx₂⟩ := hA.u2 hnm μ D DN hμ hD hDN φ₁ hφ₁
  have hjj : n + 1 + j - n - 1 = j := by omega
  rw [hjj]
  refine ⟨fun s => GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' s, max x₁ x₂, hdiff, fun s hs => ⟨fun a ha => ?_, ?_⟩⟩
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
      linear_combination (w (archimedeanEmbedding hl x) * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) * archimedeanCharacter_true_mul_false u
    have ee := D₀.euler' hEc s hc (hi.congr (ae_of_all _ key)) a ha
    refine he1.trans ?_
    rw [integral_congr_ae (ae_of_all _ key), ee]
    simp
  · obtain ⟨hi2, he2⟩ := hx₂ s (lt_of_le_of_lt (le_max_right _ _) hs)
    rw [← he] at hi2 he2
    have key2 : ∀ h, PartialWhittakerCoefficient (χb K false) 1 φ₁ (em hnm.le h) * PartialWhittakerCoefficient (χb K !false) 1 (ti φ') h * ((ad h : ℝ) : ℂ) ^ (s - e) =
        pW (fun x => f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e))
          (LocalIntegrand j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (fun v => tilde (W' v)) s) h := fun h => by
      have pj : pW w' W' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT h) = w' (tI h.1) * ∏ᶠ v, tilde (W' v) (cp v h.2) := pW_Jg_mul_iT w' W' h
      rw [he, ← D₁.global_integrand_eq_pureTensor_localIntegrand s (fun x => f x * Kc) (fun x => w' (tI x)) h, w₁, Bool.not_false, hA.wt, hA.wk, pj]
    have hc2 : (∀ v, LocalIntegrand j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (fun v => tilde (W' v)) s v ≠ 0) →
        Continuous (fun x => f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e)) ∧
        ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) * Kc * w' (tI (u * g)) * ((adI (u * g) : ℝ) : ℂ) ^ (s - e) =
          f g * Kc * w' (tI g) * ((adI g : ℝ) : ℂ) ^ (s - e) := fun _ => by
      refine ⟨((fc.mul continuous_const).mul bc).mul (cpow_cont _), fun u hu x => ?_⟩
      simp only [archimedeanAbsDet_unipotent_mul hu]
      linear_combination (Kc * ((adI x : ℝ) : ℂ) ^ (s - e)) * fb u hu x
    have h0 : (fun x => f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e)) ≠ 0 := fun z => by
      have := congrFun z 1
      simp only [f1, archimedeanAbsDet_one, Complex.ofReal_one, Complex.one_cpow, mul_one, one_mul, Pi.zero_apply] at this
      exact mul_ne_zero Kc0 hβ this
    obtain ⟨a, ha, ea⟩ := D₁.euler hEc s hc2 (hi2.congr (ae_of_all _ key2)) h0
    refine ⟨a, ha, ?_⟩
    have v₂' : ∀ h : G K n, PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hl (iT h)) =
        c₂ * ((ad h : ℝ) : ℂ) ^ (-(j : ℂ)) * PartialWhittakerCoefficient (χb K false) (n + 1) φ₁ (em hl h) := fun h => by
      simpa only [Bool.not_true] using v₂ h
    show GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' (1 - s) = _
    rw [globalIntegral_functional_equation hμ hD hl hφ hA.au v₂' s, he2, integral_congr_ae (ae_of_all _ key2), ea]
    simp
    ring
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleEstimates
open scoped Classical ComplexConjugate ComplexOrder ENNReal
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem global_integral_eq_arch_mul_hasProd (hE : Euler) {π : Cusp K (Fin m)} (hn : 0 < n) (hnm : n < m) (hg : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (psi v))
    {ν} (hν : IsSec ν) : ∃ (c : ℝ) (μ : Measure (G K n)) (D : Set (G K n)), 0 < c ∧ μ.IsHaarMeasure ∧ IsRationalFundamentalDomain n μ D ∧
      ∀ w w' φ, IsSmoothBoundedCuspidal φ → Continuous w' →
      (∀ u, IsArchimedeanUnitriangular u → ∀ g, w' (u * g) = cb false u * w' g) → ∀ W φ' W', Adm true π W → Aut' m φ' w' W' →
      PartialWhittakerCoefficient (χb K true) 1 φ = pW w W →
      ∀ᶠ s in lR, ∀ a, HasProd (fun v => PsiJ (psi v) 0 (W v) (W' v) s) a →
        GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' s = c * (∫ x, ArchimedeanIntegrand hnm.le w w' s x ∂ν) * a := by
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨D, hD⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 n
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨c, c0, hEc⟩ := euler_ex hE hμ hDN hν
  refine ⟨c, μ, D, c0, hμ, hD, fun w w' φ hφ wc' wN' W φ' W' hW hA e₄ => ?_⟩
  have D₀ : LocalFamilyData psi 0 W W' := ⟨by omega, fun v => ⟨_, hg v, by simpa [ψb] using hW.1 v⟩, hA.cont, hA.eqv, hA.ae,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram, eventually_isSphericalEquivariant_of_admissible hW⟩
  obtain ⟨x₁, hx₁⟩ := hA.u1 hnm μ D DN hμ hD hDN φ hφ
  refine ev_lR.2 ⟨x₁, fun s hs => ?_⟩
  obtain ⟨hi, he1⟩ := hx₁ s hs
  have key : ∀ h, PartialWhittakerCoefficient (χb K true) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !true) 1 φ' h * ((ad h : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2) =
      pW (ArchimedeanIntegrand hnm.le w w' s) (LocalIntegrand 0 W W' s) h := fun h => by
    refine Eq.trans ?_ (D₀.global_integrand_eq_pureTensor_localIntegrand s (fun x => w (archimedeanEmbedding hnm.le x)) w' h)
    rw [Bool.not_true, hA.wk, e₄, pW, pW, RankinSelbergTheory.RootExchange₂.fst_em, finprod_em_eq_finprod_XF_zero D₀ hnm.le h]
  have hc : (∀ v, LocalIntegrand 0 W W' s v ≠ 0) → Continuous (ArchimedeanIntegrand hnm.le w w' s) ∧
      ∀ u, IsArchimedeanUnitriangular u → ∀ g, ArchimedeanIntegrand hnm.le w w' s (u * g) = ArchimedeanIntegrand hnm.le w w' s g := fun hne => by
    obtain ⟨ac, aN⟩ := continuous_equivariant_comp_archimedeanEmbedding hφ e₄ hnm.le (ne_pt D₀ hnm.le hW.2 hne)
    refine ⟨(ac.mul wc').mul (cpow_cont _), fun u hu x => ?_⟩
    simp only [ArchimedeanIntegrand, archimedeanAbsDet_unipotent_mul hu]
    rw [aN u hu, wN' u hu]
    linear_combination (w (archimedeanEmbedding hnm.le x) * w' x * ((adI x : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2)) * archimedeanCharacter_true_mul_false u
  have hi' := hi.congr (ae_of_all _ key)
  exact fun a ha => he1.trans (by rw [integral_congr_ae (ae_of_all _ key), D₀.euler' hEc s hc hi' a ha])
end RankinSelbergTheory.PoleAnalysis.PoleEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Function (update)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n N j : ℕ}
abbrev LF (N : ℕ) := GL (Fin N) ℂ → ℂ
def pr (w : CP K → LF N) (g : ArchimedeanGL₃ K N) : ℂ := ∏ v, w v (g.2 v)
def AdmOp (π : Cusp K (Fin N)) (v : CP K) (T : LF N → LF N) : Prop :=
  ∀ w, SmoothWhittakerFactorisation true π (pr w) → SmoothWhittakerFactorisation true π (pr (update w v (T (w v))))
theorem placeProduct_eq_mul_prod_erase₂ (w : CP K → LF N) (v) (g : ArchimedeanGL₃ K N) : pr w g = w v (g.2 v) * ∏ u ∈ Finset.univ.erase v, w u (g.2 u) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm
theorem pr_update (w : CP K → LF N) (v F) (g : ArchimedeanGL₃ K N) :
    pr (update w v F) g = F (g.2 v) * ∏ u ∈ Finset.univ.erase v, w u (g.2 u) := by
  rw [placeProduct_eq_mul_prod_erase₂ _ v, Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)])
variable {π : Cusp K (Fin N)} {v : CP K} {T : LF N → LF N} {w : CP K → LF N}
theorem operatorAt_placeProduct (g : GoodOp (opAt (K := K) v T)) (w : CP K → LF N) : opAt v T (pr w) = pr (update w v (T (w v))) := funext fun x => by
  have := congrFun (g.hom (∏ u ∈ Finset.univ.erase v, w u (x.2 u)) fun z => w v (z.2 v)) x
  simp only [opAt, Pi.smul_apply, Function.update_self, smul_eq_mul] at this
  rw [pr_update, mul_comm, ← this, opAt]
  congr 1; funext y
  rw [placeProduct_eq_mul_prod_erase₂ _ v, mul_comm]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
theorem adm_good (g : GoodOp (opAt (K := K) v T)) : AdmOp π v T := fun w h => operatorAt_placeProduct g w ▸ h.op g
theorem AdmOp.comp {T'} (a : AdmOp π v T) (b : AdmOp π v T') : AdmOp π v (T' ∘ T) := fun w h => by
  simpa using b _ (a w h)
theorem all_ops {T : CP K → LF N → LF N} (h : SmoothWhittakerFactorisation true π (pr w)) (a : ∀ v, AdmOp π v (T v)) :
    SmoothWhittakerFactorisation true π (pr fun v => T v (w v)) := by
  suffices ∀ S : Finset (CP K), SmoothWhittakerFactorisation true π (pr fun v => if v ∈ S then T v (w v) else w v) by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert v S hv ih =>
    convert a v _ ih using 2
    funext u
    by_cases e : u = v
    · subst e; simp [hv]
    · simp [e]
structure Base (π : Cusp K (Fin N)) (w : CP K → LF N) (W0 : ∀ p : Pl K, GLv (Fin N) p → ℂ) : Prop where
  fac : SmoothWhittakerFactorisation true π (pr w)
  one : ∀ v, w v 1 = 1
  adm : Adm true π W0
  one' : ∀ p, W0 p 1 = 1
def IsAdmissibleOperatorImage (π : Cusp K (Fin N)) (w : CP K → LF N) (v : CP K) (F : LF N) : Prop := ∃ T, AdmOp π v T ∧ F = T (w v)
variable {W0 : ∀ p : Pl K, GLv (Fin N) p → ℂ} {F : LF N}
theorem isAdmissibleOperatorImage_self : IsAdmissibleOperatorImage π w v (w v) := ⟨id, fun w h => by simpa using h, rfl⟩
theorem IsAdmissibleOperatorImage.op (h : IsAdmissibleOperatorImage π w v F) (a : AdmOp π v T) : IsAdmissibleOperatorImage π w v (T F) := let ⟨S, b, e⟩ := h; ⟨_, b.comp a, by rw [e]; rfl⟩
theorem Base.all (B : Base π w W0) {W : CP K → LF N} (h : ∀ v, IsAdmissibleOperatorImage π w v (W v)) : SmoothWhittakerFactorisation true π (pr W) := by
  choose T a e using h
  rw [show W = fun v => T v (w v) from funext e]; exact all_ops B.fac a
def Cst (v : CP K) (w : CP K → LF N) (A : ∀ p : Pl K, GLv (Fin N) p → ℂ) (g : G K N) : ℂ :=
  (∏ u ∈ Finset.univ.erase v, w u (g.1.2 u)) * ∏ᶠ p, A p (cp p g.2)
theorem ev_pt (w : CP K → LF N) (F A) {g : G K N} (h : g.1.2 v = 1) (y) :
    pW (pr (update w v F)) A (g * jC v y) = F y * Cst v w A g := by
  rw [pW, pr_update, Cst, mul_assoc]
  congr 2
  · simp [jC, h]
  · exact Finset.prod_congr rfl fun u hu => by simp [jC, Finset.ne_of_mem_erase hu]
  · simp [jC]
theorem whittakerCoeff_archimedeanOperator {b φ A} (g : GoodOp (opAt (K := K) v T)) (hφ : IsSmoothBoundedCuspidal φ) (e : PartialWhittakerCoefficient (χb K b) 1 φ = pW (pr (update w v F)) A) :
    PartialWhittakerCoefficient (χb K b) 1 (lift (opAt v T) φ) = pW (pr (update w v (T F))) A := by
  rw [g.wk _ _ _ (L2.ps_χb b) hφ, e, lift_pureTensor g.hom, operatorAt_placeProduct g]; simp
theorem Base.cst (B : Base π w W0) : Cst v w W0 1 = 1 := by simp [Cst, B.one, B.one']
theorem Base.phi (B : Base π w W0) (h : IsAdmissibleOperatorImage π w v F) : ∃ φ, IsSmoothBoundedCuspidal φ ∧ PartialWhittakerCoefficient (χb K true) 1 φ = pW (pr (update w v F)) W0 := by
  obtain ⟨T, a, rfl⟩ := h
  exact a w B.fac W0 B.adm
theorem continuous_jC : Continuous (jC v : GL (Fin N) ℂ → G K N) :=
  (continuous_const.prodMk (continuous_mulSingle (A := fun _ => GL (Fin N) ℂ) v)).prodMk continuous_const
theorem Base.cont (B : Base π w W0) (h : IsAdmissibleOperatorImage π w v F) : Continuous F := by
  obtain ⟨φ, a, e⟩ := B.phi h
  have := (A1.continuous_partialWhittakerCoefficient (L2.ps_χb true) a.cont 1).comp (continuous_jC (v := v))
  convert this using 1
  funext y
  simpa [B.cst, e] using (ev_pt w F W0 (g := 1) rfl y).symm
theorem Base.step (S : WhittakerColumnStepAtComplexPlace) (B : Base π w W0) (h : IsAdmissibleOperatorImage π w v F) {k} (hk : k < N) {Φ : (Fin k → ℂ) → ℂ}
    {s : (Fin k → ℂ) → Matrix (Fin k) (Fin k) ℂ} (a : ContDiff ℝ (⊤ : ℕ∞) Φ) (b : HasCompactSupport Φ)
    (c : ContDiff ℝ (⊤ : ℕ∞) s) (d : ∀ x ∈ tsupport Φ, (s x).det ≠ 0) : ∃ F', IsAdmissibleOperatorImage π w v F' ∧ ∀ h : GL (Fin k) ℂ,
      F' (emb hk.le h) = Φ (SymplecticTransfer.eA k ℂ ᵥ* h.val) * F (emb hk.le (h * (toGL (s (SymplecticTransfer.eA k ℂ ᵥ* h.val)))⁻¹)) := by
  obtain ⟨T, g, e⟩ := S K k N hk true v Φ s a b c d
  obtain ⟨φ, p, q⟩ := B.phi h
  refine ⟨_, h.op (adm_good g), fun h => ?_⟩
  have := e φ p 1 rfl h
  rwa [whittakerCoeff_archimedeanOperator g p q, q, ev_pt _ _ _ rfl, ev_pt _ _ _ rfl, B.cst, mul_one, mul_one] at this
def Bump (Ω : Set (GL (Fin 1) ℂ)) (f : LF 1) : Prop := Continuous f ∧ f 1 = 1 ∧ ∀ h, f h ≠ 0 → h ∈ Ω ∧ 0 ≤ f h
theorem bump_of {Ω} {f : LF 1} (a : Continuous f) (b : f 1 = 1)
    (c : ∀ h, f h ≠ 0 → ∃ u, UniT u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) : Bump Ω f := ⟨a, b, fun h z => by
  obtain ⟨u, p, ρ, q, rfl, r⟩ := c h z
  rw [unitriangular_fin_one_eq_one p, one_mul]; exact ⟨q, r⟩⟩
theorem Base.exists_kirillov_bump_of_oneComplexPlace (S : KirillovOneComplexPlace) {π : Cusp K (Fin (1 + 1 + j))} {w W0} (B : Base π w W0) (v) {Ω} (hΩ : Ω ∈ 𝓝 1) :
    ∃ F f, IsAdmissibleOperatorImage π w v F ∧ Bump Ω f ∧ ∀ h, F (emb (by omega) h) = f h := by
  obtain ⟨f, Θ, T, f0, f1, -, f2, -, -, -, Θ1, g, e⟩ := S K 1 j true v Ω hΩ
  obtain ⟨φ, p, q⟩ := B.phi (isAdmissibleOperatorImage_self (v := v))
  refine ⟨_, f, isAdmissibleOperatorImage_self.op (adm_good g), bump_of f0 f1 f2, fun h => ?_⟩
  have := e φ p 1 rfl h 0
  rw [whittakerCoeff_archimedeanOperator g p q, ev_pt _ _ _ rfl, ← mul_one (1 : G K _), ← map_one (jC v), q, map_one (jC v), ← map_one (jC v),
    RootExchange₂.blockElement_eq_mul_lower (by omega)] at this
  have e2 := ev_pt w (w v) W0 (g := 1) (v := v) rfl 1
  simp only [map_one, mul_one, B.cst, B.one, Function.update_eq_self] at this e2
  simpa [e2, Θ1, show of (0 : Fin j → Fin 1 → ℂ) = 0 from rfl, LocalHarmonicAnalysis.MirabolicRankinSelberg.lowerUnipotent_zero₃] using this
def τ (y : GL (Fin N) ℂ) : GL (Fin N) ℂ := Jn N ℂ * invTranspose y
theorem invT_mul_of_commRing {A : Type} [CommRing A] (a b : GL (Fin N) A) : invTranspose (a * b) = invTranspose a * invTranspose b := Units.ext (by
  show ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])
theorem τ_τ (y : GL (Fin N) ℂ) : τ (τ y) = y := by rw [τ, τ, invT_mul_of_commRing, inverseTranspose_antidiagonal, inverseTranspose_inverseTranspose₂, ← mul_assoc, SymplecticTransfer.Jn_mul_self_eq_one, one_mul]
theorem tI_snd_apply (x : ArchimedeanGL₃ K N) (u) : (tI x).2 u = τ (x.2 u) := by
  rw [tI, RootExchange₂.r2, map_mul, map_mul, L2.jG_iT_eq_invT]
  congr 1
  exact Units.ext (Matrix.ext fun a b => by
    show coE u ((Jn N K).val a b) = _
    rw [SymplecticTransfer.Jn_val, SymplecticTransfer.Jn_val]; split_ifs <;> simp)
theorem ratG_wm_complex_component (h : n ≤ N) (u : CP K) : (rationalToAdelicGL₄ K _ (wm K N n)).1.2 u = wm ℂ N n := RootExchange₂.map_weylElement _ h
theorem archimedeanBlockElement_snd_apply (h : n ≤ N) (g : ArchimedeanGL₃ K n) (x : Fin j → Fin n → ArchimedeanCompletionProduct K) (u) :
    (archimedeanBlockElement N g x).2 u = bl N (g.2 u) fun a b => (x a b).2 u := by
  rw [archimedeanBlockElement, RootExchange₂.r2, adelicBlockElement, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, RootExchange₂.map_blockElement _ h, ← RootExchange₂.r2]; rfl
def dO (n : ℕ) (T : LF N → LF N) (F : LF N) : LF N :=
  fun x => T (fun y => F (τ (y * wm ℂ N n) * (τ (wm ℂ N n))⁻¹)) (τ x * (wm ℂ N n)⁻¹)
def fl (n : ℕ) (v : CP K) (w : CP K → LF N) (u : CP K) : LF N :=
  fun y => w u (τ (y * wm ℂ N n) * Pi.mulSingle (M := fun _ => GL (Fin N) ℂ) v (τ (wm ℂ N n))⁻¹ u)
theorem pr_tI_mul_eq_pr_fl (h : n ≤ N) : (fun x => pr w (tI (x * (rationalToAdelicGL₄ K _ (wm K N n)).1) * (jC v (τ (wm ℂ N n))⁻¹ : G K N).1)) =
    pr (fl n v w) := funext fun x => Finset.prod_congr rfl fun u _ => by
  simp only [fl, Prod.snd_mul, Pi.mul_apply, tI_snd_apply, ratG_wm_complex_component h]; rfl
theorem admissible_differentialOperator (h : n ≤ N) (g : GoodOp (opAt (K := K) v T)) : AdmOp π v (dO n T) := fun w a W b => by
  obtain ⟨φ₀, p, q⟩ := a W b
  obtain ⟨-, φ, -, c, -, -, e⟩ := dualPair_fun L2.inv g p q h (jC v (τ (wm ℂ N n))⁻¹ : G K N).1
  refine ⟨φ, c, e.trans (congrArg (pW · W) (funext fun x => ?_))⟩
  rw [pr_tI_mul_eq_pr_fl h, operatorAt_placeProduct g, pr_update, pr_update]
  simp only [Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply, tI_snd_apply, ratG_wm_complex_component h]
  congr 1
  · simp only [dO]; congr 1; funext y; simp [fl]
  · exact Finset.prod_congr rfl fun u hu => by simp [fl, Finset.ne_of_mem_erase hu, τ_τ]
theorem Base.exists_dual_kirillov_local_vector (S : KirillovOneComplexPlace) {π : Cusp K (Fin (1 + 1 + j))} {w W0} (B : Base π w W0) (v) {Ω} (hΩ : Ω ∈ 𝓝 1) :
    ∃ (F : LF _) (f : LF 1) (Θ : (Fin j → Fin 1 → ℂ) → ℝ), IsAdmissibleOperatorImage π w v F ∧ Bump Ω f ∧ Continuous Θ ∧ HasCompactSupport Θ ∧
      (∀ x, 0 ≤ Θ x) ∧ Θ 0 = 1 ∧ ∀ h x, F (τ (bl _ h x * wm ℂ _ 1)) = f h * Θ x := by
  have hl : 1 ≤ 1 + 1 + j := by omega
  obtain ⟨f, Θ, T, f0, f1, -, f2, a1, a2, a3, a4, g, e⟩ := S K 1 j false v Ω hΩ
  refine ⟨_, f, Θ, isAdmissibleOperatorImage_self.op (admissible_differentialOperator hl g), bump_of f0 f1 f2, a1, a2, a3, a4, fun h x => ?_⟩
  obtain ⟨φ₀, p, q⟩ := B.fac W0 B.adm
  obtain ⟨ψ, -, c, -, d, -, -⟩ := dualPair_fun L2.inv g p q hl (jC v (τ (wm ℂ _ 1))⁻¹ : G K _).1
  rw [pr_tI_mul_eq_pr_fl hl, ← Function.update_eq_self v (fl 1 v w)] at d
  let z : G K (1 + 1 + j) := (jA (update (fun _ => τ 1 * (wm ℂ _ 1)⁻¹) v 1), (L2.LongWeylElement₂ K _ * (rationalToAdelicGL₄ K _ (wm K _ 1))⁻¹).2)
  have z1 : z.1.2 v = 1 := by simp [z, jA]
  have z2 : Cst v (fl 1 v w) (fun p => SymplecticTransfer.rt (partialLongWeylElement₂ (1 + 1 + j) 1 p) (tilde (W0 p))) z = 1 := by
    rw [Cst, Finset.prod_eq_one fun u hu => by
      simp [z, jA, fl, Finset.ne_of_mem_erase hu, τ_τ, B.one], one_mul]
    refine finprod_eq_one_of_forall_eq_one fun p => ?_
    simp only [z, Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, component_globalAntidiagonal, RootExchange₂.cp_ratG_wm hl, SymplecticTransfer.rt, inv_mul_cancel_right, tilde_eq,
      inverseTranspose_antidiagonal, SymplecticTransfer.Jn_mul_self_eq_one, B.one']
  have := e ψ c z z1 h x
  rw [whittakerCoeff_archimedeanOperator g c d, ev_pt _ _ _ z1, ← mul_one z, ← map_one (jC v), d, ev_pt _ _ _ z1, map_one, mul_one z, z2] at this
  simp only [dO, τ_τ, mul_inv_cancel_right]
  rw [show fl 1 v w v = fun y => w v (τ (y * wm ℂ _ 1) * (τ (wm ℂ _ 1))⁻¹) from funext fun y => by simp [fl]] at this
  simpa [B.one] using this
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N : ℕ}
theorem exp1 (y : GL (Fin 1) ℂ) : ∃ X, matrixExpGL X 1 = y := by
  refine ⟨diagonal fun _ => Complex.log y.val.det, Units.ext ?_⟩
  rw [AutomorphicRepresentationsGL.Loc.expG_val]
  ext i j
  simp [Matrix.exp_diagonal, Subsingleton.elim i 0, Subsingleton.elim j 0, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_log (show y.val 0 0 ≠ 0 by simpa using y.det_ne_zero)]
theorem chi_inf {χ : Cusp K (Fin 1)} {e} (h : SgnInf χ e) {φ} (hφ : φ ∈ χ.1) (g : G K 1) (x : ArchimedeanGL₃ K 1) : φ (g * (x, 1)) = φ g := by
  obtain ⟨ω, hω⟩ := (AutomorphicRepresentationsGL.gl1.2 K χ).exists
  have k : ∀ (w : CP K) y, ω.χ (adelicDet (jC w y : G K 1)) = 1 := fun w y => by
    obtain ⟨P, a, -, T, b, f, hf, z⟩ := h.2 w
    have c : ∀ f ∈ Submodule.span ℂ (principalSeriesKFinite fun i : Fin 1 => chC ((0 : CP K → Fin 1 → ℤ) w i) ((0 : CP K → Fin 1 → ℂ) w i)),
        ∀ g, f g = f 1 := fun f hf => by
      induction hf using Submodule.span_induction with
      | mem f m => exact fun g => by simpa [chC, rhoB] using m.2.2 g 1 fun i j l => absurd l (by simp [Subsingleton.elim i j])
      | zero => simp
      | add _ _ _ _ p q => exact fun g => by simp [p g, q g]
      | smul _ _ _ p => exact fun g => by simp [p g]
    obtain ⟨X, rfl⟩ := exp1 y
    have d : lieDerivativeAlong (MonoidHom.id _) X f = 0 := funext fun g => by simp [lieDerivativeAlong, c f (a hf) (g * _)]
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => T f (jC w (matrixExpGL X t))) 0 t := fun t => by
      have := (b f hf).2.2 X (jC w (matrixExpGL X t))
      rw [d, map_zero, ← sub_self t] at this
      refine (this.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
      beta_reduce; rw [← map_mul, ← AutomorphicRepresentationsGL.Loc.expG_add, add_sub_cancel]
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hω ▸ (b f hf).1)
    have r0 : r ≠ 0 := by rintro rfl; exact z (by simpa using hr.symm)
    simp only [← hr, AutomorphicRepresentationsGL.Loc.expG_zero, map_one, Pi.smul_apply, smul_eq_mul, mul_right_inj' r0, adelicDet_one] at this
    exact Units.ext this
  have k2 : (ω.χ.comp adelicDetHom).comp ((MonoidHom.inl _ _).comp (jA (K := K) (n := 1))) = 1 :=
    MonoidHom.pi_ext fun w y => k w y
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hω ▸ hφ)
  have := DFunLike.congr_fun k2 x.2
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, complexPlacesEmbedding_snd] at this
  simp only [Pi.smul_apply, adelicDet_mul, map_mul, show ω.χ (adelicDet (x, 1)) = 1 from this, mul_one]
theorem ex_one {b} {π : Cusp K (Fin N)} (g : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (ψb b v)) : ∃ W, Adm b π W ∧ ∀ p, W p 1 = 1 := by
  obtain ⟨α, a⟩ := C4.ae_hecke π
  have u : ∀ᶠ v in cofinite, Unram v (ψb (K := K) b v) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K)).mono fun v h => by
    cases b
    exacts [C4.ψf v ▸ unram_inv h, C4.ψt v ▸ h]
  have : ∀ v, ∃ W ∈ Wh (π.loc v) (ψb b v), W 1 = 1 ∧ (HeckeM (π.loc v) (α v) ∧ Unram v (ψb b v) →
      ∀ k ∈ IntegralGLSubgroup v (Fin N), ∀ g, W (g * k) = W g) := fun v => by
    by_cases e : HeckeM (π.loc v) (α v) ∧ Unram v (ψb b v)
    · obtain ⟨W, p, q⟩ := sph_cs (g v).good e.1 (g v).choose_spec.c e.2 (g v).gen
      exact ⟨W, p, cs_one q, fun _ k hk => cs_K q hk⟩
    · obtain ⟨W, p, q⟩ := (g v).one
      exact ⟨W, p, q, fun z => absurd z e⟩
  choose W p q r using this
  exact ⟨W, ⟨p, (a.and u).mono fun v h => ⟨q v, r v h⟩⟩, q⟩
theorem fac_one (F : FacEx) {χ : Cusp K (Fin 1)} {e} (u : χ.Unitary) (h : SgnInf χ e) : SmoothWhittakerFactorisation false χ 1 := by
  obtain ⟨-, i, w, -, w1, -, hw⟩ := F K 1 χ false one_pos u
  obtain ⟨W, a, b⟩ := ex_one (b := false) (π := χ) fun v => C4.ψf v ▸ (C4.gw F one_pos u v).inv
  obtain ⟨φ, m, -, q⟩ := hw χ u i W a
  suffices w = 1 from this ▸ smoothWhittakerFactorisation_of_fac (hw χ u i)
  funext x
  have := partialWhittakerCoefficient_rightTranslate₃ (χb K false) 1 φ 1 (x, 1)
  rw [show SymplecticTransfer.rt ((x, 1) : G K 1) φ = φ from funext fun g => chi_inf h m g x, q] at this
  simpa [pW, b, w1] using this.symm
theorem ex_base (F : FacEx) (P : FactorizableArchWhittaker₂) {π : Cusp K (Fin N)} (hN : 0 < N) (u : π.Unitary) : ∃ w W0, Base π w W0 := by
  obtain ⟨w, a, b⟩ := P K N π true hN u
  obtain ⟨W, c, d⟩ := ex_one (b := true) (π := π) fun v => C4.ψt v ▸ C4.gw F hN u v
  exact ⟨w, W, smoothWhittakerFactorisation_of_fac b, fun v => (a v).2.1, c, d⟩
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Function (update)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N j : ℕ}
def LC (t : ℂˣ) : ℝ := ‖t.val‖ ^ 2
def LR (r : ℝ≥0ˣ) : ℝ := (r.val : ℝ) ^ 2
theorem zero_lt_LC (t) : 0 < LC t := pow_pos (norm_pos_iff.2 t.ne_zero) 2
theorem LR_pos (r) : 0 < LR r := pow_pos (NNReal.coe_pos.2 r.ne_zero.bot_lt) 2
theorem continuous_LC : Continuous LC := by unfold LC; fun_prop
theorem LR_cont : Continuous LR := by unfold LR; fun_prop
def ηC : Measure ℂˣ := Measure.haar
def ηR : Measure ℝ≥0ˣ := Measure.haar
instance : ηC.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure ℂˣ).IsHaarMeasure
instance : ηR.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure ℝ≥0ˣ).IsHaarMeasure
def om (h : 1 ≤ N) (F : LF N) (t : ℂˣ) : ℂ := F (emb h (sc t))
theorem sc_cont : Continuous sc := gl_emb.continuous_iff.2
  (continuous_matrix fun i j => by simp [sc, Subsingleton.elim i j]; fun_prop)
theorem continuous_om₂ (h : 1 ≤ N) {F : LF N} (c : Continuous F) : Continuous (om h F) :=
  c.comp (gl_emb.continuous_iff.2 (continuous_matrix fun a b => by
    simp only [Function.comp, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    split_ifs <;> first | exact continuous_const | exact (Units.continuous_val.comp sc_cont).matrix_elem _ _))
theorem adI_cpow_eq_prod_norm_det_sq_cpow {n} (g : ArchimedeanGL₃ K n) (z : ℂ) : (adI g : ℂ) ^ z = ∏ v, ((‖(g.2 v).val.det‖ ^ 2 : ℝ) : ℂ) ^ z := by
  rw [archimedeanAbsDet_eq_prod_complex, Lc.cpow_prod _ _ fun _ => by positivity]
theorem int1 {ν c} (P : Push ν (p1 (K := K)) (1 : _ →* ℝ≥0) (Measure.pi fun _ => ηC) c) {ω : CP K → ℂˣ → ℂ}
    (m : ∀ v, Continuous (ω v)) (z : ℂ) {A : ArchimedeanGL₃ K 1 → ℂ} (e : ∀ x, A x = (∏ v, ω v (p1 x v)) * (adI x : ℂ) ^ z) :
    ∫ x, A x ∂ν = c * ∏ v, MellinIntegral ηC LC (ω v) z ∧ (Integrable A ν → ∀ v, (∀ u, u ≠ v → ω u ≠ 0) → MellinIntegrable ηC LC (ω v) z) := by
  have c1 : ∀ v, Continuous fun t => ω v t * (LC t : ℂ) ^ z := fun v => (m v).mul (continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC z)
  obtain ⟨a, b⟩ := P (fun q => ∏ v, ω v (q v) * (LC (q v) : ℂ) ^ z)
    (continuous_finsetProd _ fun v _ => (c1 v).comp (continuous_apply v)).measurable
  have : (fun x => (((1 : _ →* ℝ≥0) (p1 x) : ℝ) : ℂ) * ∏ v, ω v (p1 x v) * (LC (p1 x v) : ℂ) ^ z) = A := funext fun x => by
    rw [e, adI_cpow_eq_prod_norm_det_sq_cpow, Finset.prod_mul_distrib]; simp [LC, p1]
  rw [this] at a b
  refine ⟨a.trans (congrArg _ (integral_fintype_prod_eq_prod fun v t => ω v t * (LC t : ℂ) ^ z)), fun i v n0 =>
    int_fac c1 (b.1 i) v fun u hu y => n0 u hu (funext fun t => ?_)⟩
  exact (mul_eq_zero.1 (congrFun y t)).resolve_right (by simp [(zero_lt_LC t).ne'])
theorem af1 (h : 1 ≤ N) (W : CP K → LF N) (s) (x : ArchimedeanGL₃ K 1) :
    ArchimedeanIntegrand h (pr W) 1 s x = (∏ v, om h (W v) (p1 x v)) * (adI x : ℂ) ^ (s - ((N : ℂ) - (1 : ℕ)) / 2) := by
  simp only [ArchimedeanIntegrand, pr, om, p1, sc_det, archimedeanEmbedding_snd, Pi.one_apply, mul_one]
def Nar (z : ℂ) (Ω : Set (GL (Fin 1) ℂ)) : Prop :=
  IsCompact Ω ∧ ∀ h ∈ Ω, 0 < ((LC (GeneralLinearGroup.det h) : ℂ) ^ z).re
theorem det_cont : Continuous (GeneralLinearGroup.det : GL (Fin 1) ℂ → ℂˣ) := Units.isEmbedding_val₀.continuous_iff.2
  (show Continuous fun g : GL (Fin 1) ℂ => g.val.det from Continuous.matrix_det (by fun_prop))
theorem exists_mem_nhds_one_nar (z : ℂ) : ∃ Ω ∈ 𝓝 1, Nar z Ω := by
  obtain ⟨Ω, a, b, c⟩ := exists_compact_subset (x := (1 : GL (Fin 1) ℂ)) (isOpen_lt (continuous_const (y := (0 : ℝ)))
    (Complex.continuous_re.comp ((continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC z).comp det_cont))) (by simp [LC])
  exact ⟨Ω, mem_interior_iff_mem_nhds.1 b, a, fun h hh => c hh⟩
theorem det_sc (t) : GeneralLinearGroup.det (sc t) = t := Units.ext (by simp [sc])
theorem differentiable_mellin_mul_and_ne_zero {z Ω f} (a : Nar z Ω) (b : Bump Ω f) {g : ℂˣ → ℝ} (m : Measurable g) {C} (p : ∀ t, 0 < g t ∧ g t ≤ C) :
    Differentiable ℂ (MellinIntegral ηC LC fun t => f (sc t) * g t) ∧ MellinIntegral ηC LC (fun t => f (sc t) * g t) z ≠ 0 := by
  have c := b.1.comp sc_cont
  have k : HasCompactSupport fun t => f (sc t) := HasCompactSupport.intro (a.1.image det_cont) fun t ht =>
    by_contra fun y => ht ⟨_, (b.2.2 _ y).1, det_sc t⟩
  have i : ∀ s, MellinIntegrable ηC LC (fun t => f (sc t) * g t) s := fun s => by
    simpa only [MellinIntegrable, mul_right_comm, Function.comp] using (mellinIntegrable_of_hasCompactSupport (μ := ηC) continuous_LC zero_lt_LC c k s).mul_bdd
      (Complex.measurable_ofReal.comp m).aestronglyMeasurable (.of_forall fun t => by
        simpa [abs_of_pos (p t).1] using (p t).2)
  refine ⟨fun s => (differentiableOn_mellin_halfPlane continuous_LC zero_lt_LC (c.measurable.mul (Complex.measurable_ofReal.comp m)) (a := s.re - 1)
    fun σ _ => i σ).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (sub_one_lt s.re)), ?_⟩
  simp only [MellinIntegral, mul_assoc]
  refine int_ne (x₀ := 1) c (by simpa only [MellinIntegrable, mul_assoc] using i z) (by simp [sc, b.2.1]) fun t y => ⟨(b.2.2 _ y).2, ?_⟩
  rw [Complex.re_ofReal_mul]; exact mul_pos (p t).1 (by simpa only [det_sc] using a.2 _ (b.2.2 _ y).1)
def Nrm (h : G2) : Prop := h.val = sM (tt h) (h.val 1)
theorem exists_eq_unipotent_mul_nrm (g : ArchimedeanGL₃ K 2) : ∃ u g0, IsArchimedeanUnitriangular u ∧ (∀ v, Nrm (g0.2 v)) ∧ g = u * g0 := by
  choose y hy using fun v => dec (g.2 v)
  refine ⟨(eN y).1, (eN y).1⁻¹ * g, L1.mem_archimedeanUnipotent_iff.1 (eN y).2, fun v => ?_, by simp⟩
  have e : ((eN y).1⁻¹ * g).2 v = uy (-y v) * g.2 v := congrArg (· * g.2 v) (Units.ext rfl)
  rw [Nrm, e, (tt_N (uniT_uy _) _).1, lastRow_unipotent_mul₂]
  exact (Units.inv_mul_eq_iff_eq_mul (uy (y v))).2 (hy v)
theorem cb_mul_of_InN (b) {n} {u u' : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) (h' : IsArchimedeanUnitriangular u') : cb b (u * u') = cb b u * cb b u' := by
  have : genericUnipotentCharacter (u * u') = genericUnipotentCharacter u * genericUnipotentCharacter u' := by
    simp only [genericUnipotentCharacter, Prod.snd_mul, Pi.mul_apply, SymplecticTransfer.superdiagonalSum_mul (h.2 _) (h'.2 _), Finset.univ_eq_empty, Finset.sum_empty,
      zero_add, Complex.add_re, mul_add, Finset.sum_add_distrib, Circle.exp_add, Circle.coe_mul]
  cases b <;> simp [cb, this]
theorem sM_mul_conjTranspose (t x) : sM t x * (sM t x)ᴴ = diagonal ![((‖t‖ ^ 2 * r2 x : ℝ) : ℂ), (r2 x : ℂ)] := by
  have e : ((‖t‖ ^ 2 : ℝ) : ℂ) = t * conj t := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext i k
  fin_cases i <;> fin_cases k <;> simp only [Complex.ofReal_mul, e, r2_c] <;> simp [sM, mul_apply, Fin.sum_univ_two] <;> ring
def NormMulScaledBesselK (μ : ℂ) (t : ℂˣ) : ℂ := (‖t.val‖ : ℂ) * ScaledBesselK μ ‖t.val‖
theorem sphericalWhittaker_unipotent_mul_eq_prod_Bf {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (h : IsSphericalWhittakerComplex u₁ u₂ w) (e : u₁ + u₂ = 0) {u g : ArchimedeanGL₃ K 2} (hu : IsArchimedeanUnitriangular u)
    (hg : ∀ v, Nrm (g.2 v)) : w (u * g) = cb false u * ∏ v, NormMulScaledBesselK (u₁ - u₂) (tt (g.2 v)) := by
  let y : CP K → Fin 2 → ℝ := fun v => ![‖(tt (g.2 v)).val‖ * √(r2 ((g.2 v).val 1)), √(r2 ((g.2 v).val 1))]
  have s0 : ∀ v, 0 < √(r2 ((g.2 v).val 1)) := fun v => Real.sqrt_pos.2 (r2_pos _)
  have y0 : ∀ v i, 0 < y v i := fun v i => by
    fin_cases i
    exacts [mul_pos (norm_pos_iff.2 (tt _).ne_zero) (s0 v), s0 v]
  let t : ArchimedeanGL₃ K 2 := jA fun v => SymplecticTransfer.dg fun i => Units.mk0 (y v i : ℂ) (Complex.ofReal_ne_zero.2 (y0 v i).ne')
  have := h.2 u t (t⁻¹ * g) y hu y0 (fun v => rfl) fun v => Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 (by
    have a : ((t⁻¹ * g).2 v).val = diagonal (fun i => (y v i : ℂ)⁻¹) * (g.2 v).val := by
      simp [t, jA, ← SymplecticTransfer.diagonalGL_inv₃, SymplecticTransfer.diagonalGL_val]
    have b := sM_mul_conjTranspose (tt (g.2 v)) ((g.2 v).val 1)
    rw [← hg v] at b
    rw [a, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g.2 v).val, b, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have r := Real.mul_self_sqrt (r2_nn ((g.2 v).val 1))
    have := s0 v
    have := norm_pos_iff.2 (tt (g.2 v)).ne_zero
    fin_cases i <;> simp only [y, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, Pi.star_apply,
      ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_eq_one] <;>
      generalize √(r2 _) = q at * <;> rw [← r] <;> field_simp))
  rw [mul_assoc, mul_inv_cancel_left] at this
  rw [this, e]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  simp [y, NormMulScaledBesselK, (s0 v).ne']
theorem sphericalWhittaker_unipotent_mul {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (h : IsSphericalWhittakerComplex u₁ u₂ w) (e : u₁ + u₂ = 0) (u) (hu : IsArchimedeanUnitriangular u) (g) :
    w (u * g) = cb false u * w g := by
  obtain ⟨u', g, a, b, rfl⟩ := exists_eq_unipotent_mul_nrm g
  rw [← mul_assoc, sphericalWhittaker_unipotent_mul_eq_prod_Bf h e (L1.mem_archimedeanUnipotent_iff.1 (mul_mem (L1.mem_archimedeanUnipotent_iff.2 hu) (L1.mem_archimedeanUnipotent_iff.2 a))) b, sphericalWhittaker_unipotent_mul_eq_prod_Bf h e a b, cb_mul_of_InN _ hu a, mul_assoc]
theorem nrm_div {h : G2} (n : Nrm h) (l : ℂˣ) :
    h * (toGL (sM l (SymplecticTransfer.eA 2 ℂ ᵥ* h.val)))⁻¹ = emb one_le_two (sc (tt h * l⁻¹)) := by
  have r : SymplecticTransfer.eA 2 ℂ ᵥ* h.val = h.val 1 := funext fun b => LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂ (k := 1) h.val b
  rw [mul_inv_eq_iff_eq_mul, r]
  refine Units.ext (n.trans ?_)
  rw [Units.val_mul, Ld.tv ((Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [det_auxMatrix]; exact (mul_ne_zero l.ne_zero (r2_ne h)).isUnit))]
  generalize hq : tt h * l⁻¹ = q
  rw [show tt h = q * l by simp [← hq]]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [sM, mul_apply, Fin.sum_univ_two, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, sc, mul_assoc]
theorem contDiff_sM (l : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (sM l) :=
  (IsLinearMap.mk' (R := ℝ) (sM l) ⟨fun x y => by ext i k; fin_cases i <;> fin_cases k <;> simp [sM] <;> ring,
    fun c x => by ext i k; fin_cases i <;> fin_cases k <;> simp [sM] <;> ring⟩).toContinuousLinearMap.contDiff
theorem ex_phi (z : ℂ) : ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => (φ (r2 x) : ℂ)) ∧ HasCompactSupport (fun x => (φ (r2 x) : ℂ)) ∧
    (∀ x ∈ tsupport fun x => (φ (r2 x) : ℂ), r2 x ≠ 0) ∧ Continuous φ ∧ Differentiable ℂ (MellinIntegral ηR LR fun r => φ r.val) ∧
    MellinIntegral ηR LR (fun r => φ r.val) z ≠ 0 := by
  have c : ContinuousAt (fun r : ℝ => (((r ^ 2 : ℝ) : ℂ) ^ z).re) 1 := Complex.continuous_re.continuousAt.comp
    (ContinuousAt.cpow (by fun_prop) continuousAt_const (by simp))
  obtain ⟨δ, d0, hd⟩ := Metric.eventually_nhds_iff.1 (c.eventually (lt_mem_nhds (show (0 : ℝ) < _ by simp)))
  have m0 : 0 < min δ (1 / 2) := lt_min d0 (by norm_num)
  let φ : ContDiffBump (1 : ℝ) := ⟨min δ (1 / 2) / 2, min δ (1 / 2), half_pos m0, half_lt_self m0⟩
  have sp : ∀ r, φ r ≠ 0 → dist r 1 < δ ∧ r ∈ Icc (1 / 2 : ℝ) 2 := fun r h => by
    have : dist r 1 < min δ (1 / 2) := φ.support_eq.le h
    have a := abs_lt.1 (this.trans_le (min_le_right _ _))
    exact ⟨this.trans_le (min_le_left _ _), by linarith [a.1], by linarith [a.2]⟩
  have rc : ContDiff ℝ (⊤ : ℕ∞) r2 := by
    simp only [show r2 = fun x => ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 from funext fun x => by simp [r2, Complex.normSq_eq_norm_sq]]
    exact ((contDiff_apply ℝ ℂ 0).norm_sq ℝ).add ((contDiff_apply ℝ ℂ 1).norm_sq ℝ)
  have cr : Continuous fun r : ℝ≥0ˣ => ((φ r.val : ℝ) : ℂ) := Complex.continuous_ofReal.comp (φ.continuous.comp (by fun_prop))
  have kr : HasCompactSupport fun r : ℝ≥0ˣ => ((φ r.val : ℝ) : ℂ) := HasCompactSupport.intro
    ((NNReal.isEmbedding_coe.comp Units.isEmbedding_val₀).isInducing.isCompact_preimage' (isCompact_Icc (a := 1 / 2) (b := 2))
      fun r hr => ⟨Units.mk0 ⟨r, by linarith [hr.1]⟩ fun e => by
        have : r = 0 := congrArg NNReal.toReal e
        linarith [hr.1], rfl⟩)
    fun r hr => by_contra fun e => hr (sp _ (by simpa using e)).2
  refine ⟨φ, Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp rc), HasCompactSupport.intro (isCompact_closedBall 0 2)
    fun x hx => by_contra fun e => hx ?_, fun x hx => ?_, φ.continuous, differentiable_mellin_of_hasCompactSupport LR_cont LR_pos cr kr,
    int_ne (x₀ := 1) cr (mellinIntegrable_of_hasCompactSupport LR_cont LR_pos cr kr z) (by simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)])
      fun r e => ⟨by exact_mod_cast φ.nonneg, hd (sp _ (by simpa using e)).1⟩⟩
  · have := (sp _ (by simpa using e)).2.2
    simp only [r2, Complex.normSq_eq_norm_sq] at this
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg two_pos.le).2 fun i => ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith [sq_nonneg (‖x 0‖ - 1), sq_nonneg (‖x 1‖ - 1)]
  · have : x ∈ {x | 1 / 2 ≤ r2 x} := closure_minimal (fun x e => (sp _ (by simpa using e)).2.1)
      (isClosed_le continuous_const r2_cont) hx
    exact (lt_of_lt_of_le (by norm_num) this).ne'
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open Complex MeasureTheory Set Filter Topology Polynomial
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
open RankinSelbergTheory.ArchimedeanUnfolding₂ (LC ηC zero_lt_LC continuous_LC)
def φ (t : ℂˣ) : ℝ := Real.log (LC t)
theorem φ_cont : Continuous φ := continuous_LC.log fun t => (zero_lt_LC t).ne'
theorem LC_map_mul (t r : ℂˣ) : LC (t * r) = LC t * LC r := by
  simp [LC, mul_pow]
theorem φ_mul (t r) : φ (t * r) = φ t + φ r := by
  unfold φ
  rw [LC_map_mul, Real.log_mul (zero_lt_LC t).ne' (zero_lt_LC r).ne']
theorem φ_inv (t : ℂˣ) : φ t⁻¹ = -φ t := by
  have := φ_mul t t⁻¹
  have e : φ 1 = 0 := by simp [φ, LC]
  rw [mul_inv_cancel, e] at this
  linarith
theorem exp_phi_eq_LC (t : ℂˣ) : Real.exp (φ t) = LC t := Real.exp_log (zero_lt_LC t)
theorem norm_exp (t : ℂˣ) : ‖t.val‖ = Real.exp (φ t / 2) := by
  have h := exp_phi_eq_LC t
  unfold LC at h
  have : Real.exp (φ t / 2) ^ 2 = ‖t.val‖ ^ 2 := by
    rw [← Real.exp_nat_mul, ← h]
    congr 1
    ring
  exact ((pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 this.symm)
theorem LC_cpow_eq_cexp (t : ℂˣ) (s : ℂ) : (LC t : ℂ) ^ s = cexp (s * φ t) := by
  have h : (LC t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_LC t).ne'
  rw [cpow_def_of_ne_zero h, ← ofReal_log (zero_lt_LC t).le, mul_comm]
  rfl
def ε (z : ℂ) : ℂˣ := ⟨cexp z, cexp (-z), by rw [← Complex.exp_add]; simp, by rw [← Complex.exp_add]; simp⟩
theorem ε_cont : Continuous ε := Units.continuous_iff.2 ⟨Complex.continuous_exp, by
  change Continuous fun z => cexp (-z)
  fun_prop⟩
theorem φ_ε (z : ℂ) : φ (ε z) = 2 * z.re := by
  simp only [φ, LC, ε, Units.val_mk, Complex.norm_exp, ← Real.exp_nat_mul, Real.log_exp]
  simp
def ε₁ (u : ℝ) : ℂˣ := ε ((u / 2 : ℝ) : ℂ)
theorem ε₁_cont : Continuous ε₁ := ε_cont.comp (by fun_prop)
theorem φ_ε₁ (u) : φ (ε₁ u) = u := by simp [ε₁, φ_ε]; ring
theorem ε_log (t : ℂˣ) : ε (Complex.log t.val) = t := Units.ext (by simp [ε, Complex.exp_log t.ne_zero])
theorem cpt {K : Set ℝ} (h : IsCompact K) : ∃ C, IsCompact C ∧ φ ⁻¹' K ⊆ C := by
  obtain ⟨a, ha⟩ := h.bddBelow
  obtain ⟨b, hb⟩ := h.bddAbove
  have hab : K ⊆ Icc a b := fun y hy => ⟨ha hy, hb hy⟩
  refine ⟨ε '' (Icc (a / 2) (b / 2) ×ℂ Icc (-Real.pi) Real.pi), ((isCompact_Icc.reProdIm isCompact_Icc)).image ε_cont, fun t ht => ?_⟩
  refine ⟨Complex.log t.val, ?_, ε_log t⟩
  have e := φ_ε (Complex.log t.val)
  rw [ε_log] at e
  have := hab ht
  rw [e] at this
  exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩⟩
instance : (ηC.map φ).IsAddHaarMeasure where
  map_add_left_eq_self g := by
    rw [Measure.map_map (measurable_const_add g) φ_cont.measurable]
    have e : (fun x => g + x) ∘ φ = φ ∘ fun t => ε₁ g * t := funext fun t => by simp [φ_mul, φ_ε₁]
    rw [e, ← Measure.map_map φ_cont.measurable (measurable_const_mul _), map_mul_left_eq_self]
  lt_top_of_isCompact K := by
    intro hK
    obtain ⟨C, c, hC⟩ := cpt hK
    rw [← hK.measure_closure, Measure.map_apply φ_cont.measurable isClosed_closure.measurableSet]
    obtain ⟨C', c', hC'⟩ := cpt hK.closure
    exact (measure_mono hC').trans_lt c'.measure_lt_top
  open_pos U hU hn := by
    have : (ηC.map φ).IsOpenPosMeasure := φ_cont.isOpenPosMeasure_map fun u => ⟨ε₁ u, φ_ε₁ u⟩
    exact hU.measure_ne_zero _ hn
theorem push : ∃ c : ℝ, 0 < c ∧ ∀ F : ℝ → ℂ, Measurable F →
    (∫ t, F (φ t) ∂ηC = c * ∫ u, F u) ∧ (Integrable (fun t => F (φ t)) ηC ↔ Integrable F) := by
  have e := Measure.isAddLeftInvariant_eq_smul (ηC.map φ) (volume : Measure ℝ)
  have p := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (ηC.map φ) (volume : Measure ℝ)
  set c := Measure.addHaarScalarFactor (ηC.map φ) (volume : Measure ℝ)
  refine ⟨c, by exact_mod_cast p, fun F m => ⟨?_, ?_⟩⟩
  · rw [← integral_map φ_cont.aemeasurable m.aestronglyMeasurable, e, integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  · change Integrable (F ∘ φ) ηC ↔ _
    rw [← integrable_map_measure m.aestronglyMeasurable φ_cont.aemeasurable, e]
    have e' : (c • (volume : Measure ℝ)) = (c : ENNReal) • volume := rfl
    rw [e']
    exact integrable_smul_measure (by simpa using p.ne') ENNReal.coe_ne_top
end RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
end
end
section
open Complex MeasureTheory Set Filter Topology Polynomial
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
open RankinSelbergTheory.ArchimedeanUnfolding₂ (LC ηC zero_lt_LC continuous_LC MellinIntegral MellinIntegrable)
variable {ω : ℂˣ → ℂ}
structure ContinuousRapidDecay (ω : ℂˣ → ℂ) : Prop where
  cont : Continuous ω
  bd : ∀ N : ℕ, ∃ C, ∀ t, ‖ω t‖ ≤ C * (1 + ‖t.val‖) ^ (-(N : ℝ))
theorem ContinuousRapidDecay.bd0 (h : ContinuousRapidDecay ω) : ∃ C, ∀ t, ‖ω t‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bd 0
  exact ⟨C, fun t => by simpa using hC t⟩
theorem ContinuousRapidDecay.bdN (h : ContinuousRapidDecay ω) (N : ℕ) : ∃ C, ∀ t, ‖ω t‖ ≤ C * Real.exp (-(N / 2) * φ t) := by
  obtain ⟨C, hC⟩ := h.bd N
  have C0 : 0 ≤ C := by
    have := hC 1
    by_contra c
    have : C * (1 + ‖(1 : ℂˣ).val‖) ^ (-(N : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 c) (Real.rpow_pos_of_pos (by positivity) _)
    linarith [norm_nonneg (ω 1), hC 1]
  refine ⟨C, fun t => (hC t).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩
  have p : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  refine (Real.rpow_le_rpow_of_nonpos p (by linarith) (by simp)).trans (le_of_eq ?_)
  rw [norm_exp, ← Real.exp_mul]
  congr 1
  ring
theorem integrable_of_two_sided_exp_decay {F : ℂˣ → ℂ} (c : Continuous F) {δ₁ δ₂ C₁ C₂ : ℝ} (h : 0 < δ₁) (h' : 0 < δ₂)
    (h1 : ∀ t, φ t ≤ 0 → ‖F t‖ ≤ C₁ * Real.exp (δ₁ * φ t))
    (h2 : ∀ t, 0 < φ t → ‖F t‖ ≤ C₂ * Real.exp (-δ₂ * φ t)) : Integrable F ηC := by
  obtain ⟨c₀, -, P⟩ := push
  let f : ℝ → ℝ := fun u => (Iic (0 : ℝ)).indicator (fun u => C₁ * Real.exp (δ₁ * u)) u + (Ioi (0 : ℝ)).indicator (fun u => C₂ * Real.exp (-δ₂ * u)) u
  have fm : Measurable f := ((by fun_prop : Measurable fun u : ℝ => C₁ * Real.exp (δ₁ * u)).indicator measurableSet_Iic).add
    ((by fun_prop : Measurable fun u : ℝ => C₂ * Real.exp (-δ₂ * u)).indicator measurableSet_Ioi)
  have fi : Integrable f := by
    refine Integrable.add ?_ ?_
    · exact IntegrableOn.integrable_indicator (Integrable.const_mul (integrableOn_exp_mul_Iic h 0) C₁) measurableSet_Iic
    · exact IntegrableOn.integrable_indicator (Integrable.const_mul (exp_neg_integrableOn_Ioi 0 h') C₂) measurableSet_Ioi
  have := ((P (fun u => (f u : ℂ)) (Complex.measurable_ofReal.comp fm)).2.2 fi.ofReal).norm
  refine this.mono' c.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rcases le_or_gt (φ t) 0 with l | l
  · have a1 : φ t ∈ Iic (0 : ℝ) := l
    have a2 : φ t ∉ Ioi (0 : ℝ) := not_lt.2 l
    simpa [f, a1, a2, l, not_lt.2 l] using h1 t l
  · have a1 : φ t ∉ Iic (0 : ℝ) := not_le.2 l
    have a2 : φ t ∈ Ioi (0 : ℝ) := l
    simpa [f, a1, a2, l, not_le.2 l] using h2 t l
theorem mi (h : ContinuousRapidDecay ω) {s : ℂ} (hs : 0 < s.re) : Integrable (fun t => ω t * cexp (s * φ t)) ηC := by
  obtain ⟨C₀, h0⟩ := h.bd0
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * s.re + 2)
  obtain ⟨C, hC⟩ := h.bdN N
  have nn : ∀ t, ‖cexp (s * φ t)‖ = Real.exp (s.re * φ t) := fun t => by
    rw [Complex.norm_exp]; simp
  refine integrable_of_two_sided_exp_decay (C₁ := C₀) (C₂ := C) (δ₁ := s.re) (δ₂ := 1) (h.cont.mul (by have := φ_cont; fun_prop)) hs one_pos (fun t _ => ?_) fun t l => ?_
  · rw [norm_mul, nn]
    exact mul_le_mul_of_nonneg_right (h0 t) (Real.exp_pos _).le
  · rw [norm_mul, nn]
    refine (mul_le_mul_of_nonneg_right (hC t) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have C0 : 0 ≤ C := by
      by_contra c
      linarith [norm_nonneg (ω t), hC t, mul_neg_of_neg_of_pos (not_le.1 c) (Real.exp_pos (-(N / 2) * φ t))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C0
    nlinarith
def e0 (q : ℂ[X]) (x : ℂ) (u : ℝ) : ℂ := q.eval (u : ℂ) * gw x u
theorem e0_cont (q x) : Continuous (e0 q x) := poly_cont q x
theorem e0_mul (q x z) (u : ℝ) : e0 q x u * cexp (z * u) = q.eval (u : ℂ) * gw (x + z) u := by
  rw [e0, mul_assoc, gw_mul_cexp]
theorem e0_int (q x z) : Integrable fun u : ℝ => e0 q x u * cexp (z * u) := by
  simp only [e0_mul]
  exact poly_int q _
theorem integrable_e0_mul_cexp (q x z) : Integrable (fun r => e0 q x (φ r) * cexp (z * φ r)) ηC := by
  obtain ⟨c₀, -, P⟩ := push
  exact (P (fun u => e0 q x u * cexp (z * u)) ((e0_cont q x).mul (by fun_prop)).measurable).2.2 (e0_int q x z)
theorem integrable_e0_comp_phi (q x) : Integrable (fun r => e0 q x (φ r)) ηC := by
  simpa using integrable_e0_mul_cexp q x 0
def A (q : ℂ[X]) (x : ℂ) (ω : ℂˣ → ℂ) (t : ℂˣ) : ℂ := ∫ r, e0 q x (φ r) * ω (t * r) ∂ηC
theorem A_rad (q x) (ω : ℂˣ → ℂ) (t t' : ℂˣ) (e : φ t = φ t') : A q x ω t = A q x ω t' := by
  set v := t⁻¹ * t'
  have hv : φ v = 0 := by simp [v, φ_mul, φ_inv, e]
  have := integral_mul_left_eq_self (μ := ηC) (fun r => e0 q x (φ r) * ω (t * r)) v
  rw [A, A, ← this]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [φ_mul, hv, zero_add, v, ← mul_assoc, mul_inv_cancel, one_mul]
theorem A_cont (h : ContinuousRapidDecay ω) (q x) : Continuous (A q x ω) := by
  obtain ⟨C₀, h0⟩ := h.bd0
  refine continuous_of_dominated (bound := fun r => ‖e0 q x (φ r)‖ * C₀) (fun t => ?_) (fun t => Eventually.of_forall fun r => ?_)
    ((integrable_e0_comp_phi q x).norm.mul_const _) (Eventually.of_forall fun r => ?_)
  · exact ((e0_cont q x).comp φ_cont |>.mul (h.cont.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h0 _) (norm_nonneg _)
  · exact continuous_const.mul (h.cont.comp (by fun_prop))
theorem fubini_mellin_convolution_eq_mul (h : ContinuousRapidDecay ω) (q x) {s : ℂ} (hs : 0 < s.re) : Integrable (fun t => A q x ω t * cexp (s * φ t)) ηC ∧
    ∫ t, A q x ω t * cexp (s * φ t) ∂ηC = (∫ r, e0 q x (φ r) * cexp (-s * φ r) ∂ηC) * ∫ t, ω t * cexp (s * φ t) ∂ηC := by
  let hh : ℂˣ → ℂ := fun r => e0 q x (φ r) * cexp (-s * φ r)
  let g : ℂˣ → ℂ := fun t => ω t * cexp (s * φ t)
  have hc : Continuous hh := ((e0_cont q x).comp φ_cont).mul (by have := φ_cont; fun_prop)
  have gc : Continuous g := h.cont.mul (by have := φ_cont; fun_prop)
  have i1 : Integrable (fun z : ℂˣ × ℂˣ => hh z.1 * g z.2) (ηC.prod ηC) := (integrable_e0_mul_cexp q x (-s)).mul_prod (mi h hs)
  have mp := measurePreserving_prod_mul ηC ηC
  have m1 : Measurable fun z : ℂˣ × ℂˣ => hh z.1 * g z.2 := (hc.measurable.comp measurable_fst).mul (gc.measurable.comp measurable_snd)
  have i2 := (mp.integrable_comp m1.aestronglyMeasurable).2 i1
  have e : ((fun z : ℂˣ × ℂˣ => hh z.1 * g z.2) ∘ fun z : ℂˣ × ℂˣ => (z.1, z.1 * z.2)) =
      fun z => e0 q x (φ z.1) * ω (z.2 * z.1) * cexp (s * φ z.2) := funext fun z => by
    simp only [Function.comp, hh, g, φ_mul, mul_comm z.1 z.2]
    have : cexp (-s * φ z.1) * cexp (s * ((φ z.2 + φ z.1 : ℝ) : ℂ)) = cexp (s * φ z.2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (e0 q x (φ z.1) * ω (z.2 * z.1)) * this
  rw [e] at i2
  have e2 : ∀ t, ∫ r, e0 q x (φ r) * ω (t * r) * cexp (s * φ t) ∂ηC = A q x ω t * cexp (s * φ t) := fun t => by
    rw [integral_mul_const, A]
  constructor
  · exact i2.swap.integral_prod_left.congr (Eventually.of_forall fun t => e2 t)
  · calc ∫ t, A q x ω t * cexp (s * φ t) ∂ηC = ∫ t, ∫ r, e0 q x (φ r) * ω (t * r) * cexp (s * φ t) ∂ηC ∂ηC := by simp only [e2]
      _ = ∫ z : ℂˣ × ℂˣ, e0 q x (φ z.1) * ω (z.2 * z.1) * cexp (s * φ z.2) ∂(ηC.prod ηC) := by
          rw [integral_prod_symm _ i2]
      _ = ∫ z : ℂˣ × ℂˣ, ((fun z : ℂˣ × ℂˣ => hh z.1 * g z.2) ∘ fun z : ℂˣ × ℂˣ => (z.1, z.1 * z.2)) z ∂(ηC.prod ηC) := by rw [e]
      _ = ∫ z : ℂˣ × ℂˣ, hh z.1 * g z.2 ∂(ηC.prod ηC) := by
          have := integral_map mp.measurable.aemeasurable (μ := ηC.prod ηC) m1.aestronglyMeasurable
          rw [mp.map_eq] at this
          exact this.symm
      _ = _ := integral_prod_mul hh g
end RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
end
end
