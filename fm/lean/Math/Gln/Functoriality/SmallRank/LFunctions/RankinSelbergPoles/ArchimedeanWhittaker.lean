import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.MellinHolomorphy
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.LocalIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.ConjugateCharacters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.P1
open scoped Classical ComplexConjugate ComplexOrder ENNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
def lw (c : ℂ) (t : ℂˣ) : ℂ := (LC t : ℂ) ^ c
theorem continuous_modulusPower (c : ℂ) : Continuous (lw c) := continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC c
theorem modulusPower_ne_zero (c : ℂ) (t) : lw c t ≠ 0 := by
  simp [lw, Complex.cpow_eq_zero_iff, (zero_lt_LC t).ne']
theorem complexModulus_inv (t : ℂˣ) : LC t⁻¹ = (LC t)⁻¹ := by simp [LC]
theorem modulusPower_inv (c : ℂ) (t) : lw c t⁻¹ = lw (-c) t := by
  rw [lw, lw, complexModulus_inv, Complex.ofReal_inv, Complex.cpow_neg, Complex.inv_cpow]
  rw [Complex.arg_ofReal_of_nonneg (zero_lt_LC t).le]
  exact Real.pi_pos.ne
theorem modulusPower_add (c d : ℂ) (t) : lw (c + d) t = lw c t * lw d t :=
  Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (zero_lt_LC t).ne')
theorem complexCharacter_zero_eq_modulusPower (u : ℂ) (t : ℂˣ) : chC 0 u (t : ℂ) = lw u t := by
  have r : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  have e : LC t = ‖t.val‖ * ‖t.val‖ := by simp [LC, sq]
  rw [lw, e, ofReal_mul_cpow_of_pos₂ r r, chC, zpow_zero, one_mul, two_mul, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 r.ne')]
def wv (t : CP K → ℝ) (x : ArchimedeanGL₃ K 1) : ℂ := ∏ v, lw (t v * Complex.I) (p1 x v)
theorem continuous_heckeArchWhittaker (t : CP K → ℝ) : Continuous (wv t) :=
  continuous_finsetProd _ fun v _ => (continuous_modulusPower _).comp ((continuous_apply v).comp p1_cont)
theorem heckeArchWhittaker_ne_zero (t : CP K → ℝ) (x) : wv t x ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => modulusPower_ne_zero _ _
theorem chi_tw {χ : Hecke K} {e uu} {t : CP K → ℝ} (h : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ e uu 0 fun w => (t w : ℂ) * Complex.I) {φ} (hφ : φ ∈ χ.cusp.1) (g : G K 1)
    (x : ArchimedeanGL₃ K 1) : φ (g * (x, 1)) = wv t x * φ g := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hφ
  have d : adelicDet ((x, 1) : G K 1) = ((fun w => GeneralLinearGroup.det (x.1 w), fun w => GeneralLinearGroup.det (x.2 w)), 1) := by
    simp [adelicDet]
  have k : (χ.χ (adelicDet ((x, 1) : G K 1)) : ℂ) = wv t x := by
    rw [d, h]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, wv, p1]
    exact Finset.prod_congr rfl fun w _ => complexCharacter_zero_eq_modulusPower _ _
  simp only [Pi.smul_apply, smul_eq_mul, adelicDet_mul, map_mul, Units.val_mul, k]
  ring
theorem fac_tw {χ : Hecke K} (u : χ.cusp.Unitary) {e uu} {t : CP K → ℝ} (h : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ e uu 0 fun w => (t w : ℂ) * Complex.I) :
    SmoothWhittakerFactorisation false χ.cusp (wv t) := by
  obtain ⟨-, i, w, -, w1, -, hw⟩ := Main.facEx K 1 χ.cusp false one_pos u
  obtain ⟨W, a, b⟩ := ex_one (b := false) (π := χ.cusp) fun v => C4.ψf v ▸ (C4.gw Main.facEx one_pos u v).inv
  obtain ⟨φ, m, -, q⟩ := hw χ.cusp u i W a
  suffices w = wv t from this ▸ smoothWhittakerFactorisation_of_fac (hw χ.cusp u i)
  funext x
  have := partialWhittakerCoefficient_rightTranslate₃ (χb K false) 1 φ 1 (x, 1)
  have e1 : SymplecticTransfer.rt ((x, 1) : G K 1) φ = fun g => wv t x * φ g := funext fun g => chi_tw h m g x
  have e2 : PartialWhittakerCoefficient (χb K false) 1 (fun g => wv t x * φ g) 1 = wv t x * PartialWhittakerCoefficient (χb K false) 1 φ 1 := by
    simp only [PartialWhittakerCoefficient, mul_assoc, integral_const_mul]
  rw [e1, e2, q] at this
  simpa [pW, b, w1] using this.symm
end RankinSelbergTheory.PoleAnalysis.P1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.P1
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂ C4
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
theorem Mel_mul_lw_eq_Mel_add (f : ℂˣ → ℂ) (c z : ℂ) : MellinIntegral ηC LC (fun r => f r * lw c r) z = MellinIntegral ηC LC f (z + c) := by
  simp only [MellinIntegral, lw, mul_assoc]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (zero_lt_LC r).ne')]
  ring_nf
theorem prod_ne {ι : Type} (S : Finset ι) {f : ι → ℂ → ℂ} (d : ∀ i, Differentiable ℂ (f i)) (n : ∀ i, f i ≠ 0) :
    (fun s => ∏ i ∈ S, f i s) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact fun z => one_ne_zero (congrFun z 0 |>.trans rfl : (∏ i ∈ (∅ : Finset ι), f i 0) = 0 |> fun y => by simpa using y)
  | insert a S h ih =>
    have := mul_ne (d a) (Differentiable.fun_finsetProd (u := S) fun i _ => d i) (n a) ih
    intro z
    exact this (funext fun s => by simpa [Finset.prod_insert h] using congrFun z s)
theorem p1_tI_eq_inv (x : ArchimedeanGL₃ K 1) (v) : p1 (tI x) v = (p1 x v)⁻¹ := by
  rw [p1, p1, tI_snd_apply, τ, map_mul]
  have : Jn 1 ℂ = 1 := by
    apply Units.ext; ext i j; rw [SymplecticTransfer.Jn_val, if_pos (Subsingleton.elim _ _), Subsingleton.elim i j]; simp
  rw [this, map_one, one_mul]
  apply Units.ext
  simp [invTranspose, GeneralLinearGroup.det]
abbrev ee (j : ℕ) : ℂ := (((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2
theorem twist {j} {ρ : Cusp K (Fin (1 + 1 + j))} {w W0} (B : Base ρ w W0) (u : ρ.Unitary)
    {χ : Cusp K (Fin 1)} (D : Dat ρ χ) (u' : χ.Unitary) {t : CP K → ℝ} (f1 : SmoothWhittakerFactorisation false χ (wv t)) {a₁ b₁} (G : GammaFactorFunctionalEquation ρ χ a₁ b₁)
    {W : CP K → LF (1 + 1 + j)} {g : CP K → LF 1} {Θ : CP K → (Fin j → Fin 1 → ℂ) → ℝ} {Ω} {z0 : ℂ} (o2 : Nar z0 Ω)
    (p : ∀ v, IsAdmissibleOperatorImage ρ w v (W v)) (q : ∀ v, Bump Ω (g v)) (t1 : ∀ v, Continuous (Θ v)) (t2 : ∀ v, HasCompactSupport (Θ v))
    (t3 : ∀ v x, 0 ≤ Θ v x) (t4 : ∀ v, Θ v 0 = 1)
    (r : ∀ v h x, W v (τ (bl _ h x * wm ℂ _ 1)) = g v h * Θ v x) (l : 1 ≤ 1 + 1 + j) :
    ∃ (a : ℂ → ℂ) (c : ℂ), Differentiable ℂ a ∧ a ≠ 0 ∧ c ≠ 0 ∧ ∀ᶠ s in lR,
      a s * a₁ s * ∏ v, MellinIntegral ηC LC (om l (W v)) (s - ee j + t v * Complex.I) =
        c * (∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (1 - s - ee j + -(t v * Complex.I))) * (a s * b₁ s) := by
  have l' : 1 < 1 + 1 + j := by omega
  obtain ⟨ν, hν, c, c0, P⟩ := ms1 (K := K) (Measure.pi fun _ => ηC)
  have u1 : ∀ u : ArchimedeanGL₃ K 1, IsArchimedeanUnitriangular u → u = 1 := fun u hu => Prod.ext (Subsingleton.elim _ _) (funext fun v => unitriangular_fin_one_eq_one (hu.2 v))
  have wN : ∀ u, IsArchimedeanUnitriangular u → ∀ g, wv t (u * g) = cb false u * wv t g := fun u hu g => by simp [u1 u hu, cb, genericUnipotentCharacter, superdiagSum_one₂]
  obtain ⟨c₁, c₂, c1, c2, k⟩ := dual_global_integral_unfolding Core0.globalIntegralEntire₂ RootExchange₂.exch Eu.euler one_pos D.g hν (B.all p) (w' := wv t) (continuous_heckeArchWhittaker t)
    wN (heckeArchWhittaker_ne_zero t _) (f := pr g)
    (Θ := fun x => ∏ v, Θ v fun a b => (x a b).2 v)
    (continuous_finsetProd _ fun v _ => (q v).1.comp ((continuous_apply v).comp continuous_snd))
    (by simp [pr, (q _).2.1]) (fun u hu g => by simp [u1 u hu, cb, genericUnipotentCharacter, superdiagSum_one₂])
    (continuous_finsetProd _ fun v _ => (t1 v).comp (by fun_prop)) (theta_cpt t2)
    (fun x => Finset.prod_nonneg fun v _ => t3 v _) (Finset.prod_eq_one fun v _ => t4 v) fun h y => by
      simp only [pr, tI_snd_apply, Prod.snd_mul, Pi.mul_apply, ratG_wm_complex_component l'.le, archimedeanBlockElement_snd_apply l'.le, r, Finset.prod_mul_distrib,
        Complex.ofReal_prod]
  obtain ⟨Q, Qd, ε, J⟩ := exJ D (by omega) one_pos
  have pk := pack_lt Main.conjugateRankinSelbergEntire₂ D one_pos l' u u' J fun W W' a b =>
    let ⟨_, A⟩ := aut_of (m := 1 + 1 + j) Core0.cuspidalUnfolding_holds one_pos (fun p => (D.g' p).inv) f1 b; k W _ W' a A
  have bm := fun v => differentiable_mellin_mul_and_ne_zero o2 (q v) (g := fun _ => 1) measurable_const (C := 1) fun _ => ⟨one_pos, le_rfl⟩
  simp only [Complex.ofReal_one, mul_one] at bm
  rw [show (fun s => c₂ * ∫ x, pr g x * wv t (tI x) * ((adI x : ℝ) : ℂ) ^ (s - ee j)  ∂ν) =
      fun s => c₂ * (c * ∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (s - ee j + -(t v * Complex.I))) from funext fun s => by
    rw [(int1 P (ω := fun v r => g v (sc r) * lw (-(t v * Complex.I)) r)
      (fun v => ((q v).1.comp sc_cont).mul (continuous_modulusPower _)) (s - ee j) fun x => by
        simp only [pr, wv, p1_tI_eq_inv, modulusPower_inv]; simp only [Finset.prod_mul_distrib, sc_det, p1]).1]
    simp only [Mel_mul_lw_eq_Mel_add]] at pk
  have dd : Differentiable ℂ fun s => c₂ * (c * ∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (s - ee j + -(t v * Complex.I))) :=
    ((Differentiable.fun_finsetProd fun v _ => (bm v).1.comp (by fun_prop)).const_mul _).const_mul _
  have p0 := prod_ne Finset.univ (f := fun v s => MellinIntegral ηC LC (fun r => g v (sc r)) (s - ee j + -(t v * Complex.I)))
    (fun v => (bm v).1.comp (by fun_prop)) fun v z => (bm v).2 (by
      have := congrFun z (z0 + ee j + t v * Complex.I)
      simp only [Pi.zero_apply] at this
      rwa [show z0 + ee j + t v * Complex.I - ee j + -(t v * Complex.I) = z0 by ring] at this)
  have d0 : (fun s => c₂ * (c * ∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (s - ee j + -(t v * Complex.I)))) ≠ 0 := fun z =>
    p0 (funext fun s => by
      have := congrFun z s
      simpa [c2, c0.ne'] using this)
  obtain ⟨-, i', w', -, w1, -, hw⟩ := Main.facEx K 1 χ false one_pos u'
  have sg := D.sgn w1 (hw χ u' i') (1 + 1 + j - 1)
  have s0 : ∏ᶠ v, centralCharacterNegOne (χ.loc v) ^ (1 + 1 + j - 1) ≠ 0 := sg.1 ▸ pow_ne_zero _ (inv_ne_zero sg.2)
  obtain ⟨a, da, a0, z⟩ := gam_rel pk dd d0 s0 G J
  have cc : ((c : ℂ)) ≠ 0 := by exact_mod_cast c0.ne'
  refine ⟨a, (∏ᶠ v, centralCharacterNegOne (χ.loc v) ^ (1 + 1 + j - 1)) * c₂ / c₁, da, a0, div_ne_zero (mul_ne_zero s0 c2) c1, z.mono fun s z => ?_⟩
  have e1 := (int1 P (ω := fun v r => om l (W v) r * lw (t v * Complex.I) r)
      (fun v => (continuous_om₂ l (B.cont (p v))).mul (continuous_modulusPower _)) (s - ee j) (A := ArchimedeanIntegrand l'.le (pr W) (wv t) s) fun x => by
        simp only [ArchimedeanIntegrand, pr, om, p1, sc_det, archimedeanEmbedding_snd, wv, Finset.prod_mul_distrib]).1
  simp only [Mel_mul_lw_eq_Mel_add] at e1
  rw [e1] at z
  beta_reduce at z
  generalize (∏ v, MellinIntegral ηC LC (om l (W v)) (s - ee j + t v * Complex.I)) = X at z ⊢
  generalize (∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (1 - s - ee j + -(t v * Complex.I))) = Y at z ⊢
  generalize (∏ᶠ v, centralCharacterNegOne (χ.loc v) ^ (1 + 1 + j - 1)) = σ at z ⊢
  have z2 : a s * a₁ s * (c₁ * X) * c = σ * (c₂ * Y) * (a s * b₁ s) * c := by linear_combination z
  have z3 := mul_right_cancel₀ cc z2
  field_simp
  linear_combination z3
end RankinSelbergTheory.PoleAnalysis.P1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.P1
open ArchimedeanUnfolding₂
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
theorem cancel_lR {f h : ℂ → ℂ} {σ : ℝ} (df : DifferentiableOn ℂ f {s | σ < s.re}) (dh : Differentiable ℂ h) (h0 : h ≠ 0)
    (e : ∀ᶠ s in lR, h s * f s = 0) : ∀ s, σ < s.re → f s = 0 := by
  have U : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have C : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt σ).isPreconnected
  have an : AnalyticOnNhd ℂ f {s | σ < s.re} := df.analyticOnNhd U
  have ah : AnalyticOnNhd ℂ h univ := fun z _ => dh.analyticAt z
  have anh : AnalyticOnNhd ℂ (fun s => h s * f s) {s | σ < s.re} := fun z hz => (dh.analyticAt z).mul (an z hz)
  obtain ⟨x, hx⟩ := ev_lR.1 e
  have z1 : σ < Complex.re ((max x σ + 1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_re]; linarith [le_max_right x σ]
  have zero := anh.eqOn_zero_of_preconnected_of_eventuallyEq_zero C z1 (by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show x < Complex.re ((max x σ + 1 : ℝ) : ℂ) by simp only [Complex.ofReal_re]; linarith [le_max_left x σ])] with s hs using hx s hs)
  intro s hs
  by_contra n
  refine h0 (ah.eq_of_eventuallyEq (g := 0) (z₀ := s) (fun z _ => analyticAt_const) ?_)
  filter_upwards [(an s hs).continuousAt.eventually_ne n, U.mem_nhds hs] with z p q
  exact (mul_eq_zero.1 (zero q)).resolve_right p
theorem tw_abs {X Y P R a a₁ b₁ : ℂ → ℂ} {c₀ c₃ : ℂ} {σ : ℝ} (da : Differentiable ℂ a) (a0 : a ≠ 0) (db : Differentiable ℂ b₁)
    (b0 : b₁ ≠ 0) (c3 : c₃ ≠ 0) (dX : DifferentiableOn ℂ X {s | σ < s.re}) (dY : Differentiable ℂ Y) (dP : Differentiable ℂ P)
    (dR : Differentiable ℂ R) (h : ∀ᶠ s in lR, a s * a₁ s * X s = c₀ * Y s * (a s * b₁ s))
    (g : ∀ s, a₁ s * R s = c₃ * b₁ s * P s) : ∀ s, σ < s.re → X s * P s = c₀ / c₃ * (Y s * R s) := by
  have := cancel_lR (f := fun s => X s * P s - c₀ / c₃ * (Y s * R s)) (h := fun s => a s * b₁ s) (σ := σ)
    ((dX.mul dP.differentiableOn).sub ((dY.mul dR).const_mul _).differentiableOn) (da.mul db) (C4.mul_ne da db a0 b0)
    (h.mono fun s h => by
      have g := g s
      apply mul_left_cancel₀ c3
      field_simp
      linear_combination R s * h - a s * X s * g)
  exact fun s hs => sub_eq_zero.1 (this s hs)
theorem norm_Mel_bounded_on_strip {f : ℂˣ → ℂ} (c : Continuous f) (k : HasCompactSupport f) (A B : ℝ) :
    ∃ C, ∀ z : ℂ, A ≤ z.re → z.re ≤ B → ‖MellinIntegral ηC LC f z‖ ≤ C := by
  have i : ∀ z : ℂ, Integrable (fun t => ‖f t * (LC t : ℂ) ^ z‖) ηC := fun z => (mellinIntegrable_of_hasCompactSupport continuous_LC zero_lt_LC c k z).norm
  refine ⟨∫ t, ‖f t * (LC t : ℂ) ^ (A : ℂ)‖ + ‖f t * (LC t : ℂ) ^ (B : ℂ)‖ ∂ηC, fun z a b => ?_⟩
  refine norm_integral_le_of_norm_le ((i _).add (i _)) (.of_forall fun t => ?_)
  simp only [norm_mul, norm_ofReal_cpow_eq_rpow_re_of_pos zero_lt_LC, Complex.ofReal_re, ← mul_add]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_add_rpow₂ (zero_lt_LC t) a b) (norm_nonneg _)
theorem hasExponentialStripGrowth_exp_mul_of_bounded {M : ℂ → ℂ} (hM : ∀ A B : ℝ, ∃ C, ∀ z : ℂ, A ≤ z.re → z.re ≤ B → ‖M z‖ ≤ C) (c α e : ℂ) (a₀ : ℝ) :
    HasExponentialStripGrowth a₀ fun s => c * Complex.exp (α * s) * M (1 - s - e) := by
  intro a b _
  obtain ⟨C, hC⟩ := hM (1 - b - e.re) (1 - a - e.re)
  refine ⟨‖c‖ * Real.exp (|α.re| * (|a| + |b|)) * C, |α.im|, fun s h1 h2 => ?_⟩
  have hs : |s.re| ≤ |a| + |b| := by
    rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
  have e1 : (α * s).re ≤ |α.re| * (|a| + |b|) + |α.im| * |s.im| := by
    rw [Complex.mul_re]
    have p := (le_abs_self (α.re * s.re)).trans_eq (abs_mul _ _)
    have q := (neg_le_abs (α.im * s.im)).trans_eq (abs_mul _ _)
    have r := mul_le_mul_of_nonneg_left hs (abs_nonneg α.re)
    linarith
  have e2 := hC (1 - s - e) (by simp only [Complex.sub_re, Complex.one_re]; linarith) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have C0 : 0 ≤ C := (norm_nonneg _).trans e2
  rw [norm_mul, norm_mul, Complex.norm_exp]
  calc ‖c‖ * Real.exp (α * s).re * ‖M (1 - s - e)‖
      ≤ ‖c‖ * (Real.exp (|α.re| * (|a| + |b|)) * Real.exp (|α.im| * |s.im|)) * C := by
        rw [← Real.exp_add]
        gcongr
    _ = _ := by ring
end RankinSelbergTheory.PoleAnalysis.P1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.P1
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂ C4
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates (differentiable_inverseComplexGammaFactor inverseComplexGammaFactor_ne_zero)
variable {n : ℕ}
def ArchimedeanFactorProduct (l : Fin n → ℤ) (z : Fin n → ℂ) (s : ℂ) : ℂ := ∏ i, iC (l i) (s + z i)
def DualArchimedeanFactorProduct (l : Fin n → ℤ) (z : Fin n → ℂ) (s : ℂ) : ℂ := ∏ i, iC (l i) (1 - s - z i)
theorem differentiable_Aq (l : Fin n → ℤ) (z) : Differentiable ℂ (ArchimedeanFactorProduct l z) :=
  Differentiable.fun_finsetProd fun i _ => (differentiable_inverseComplexGammaFactor _).comp (by fun_prop)
theorem differentiable_Bq (l : Fin n → ℤ) (z) : Differentiable ℂ (DualArchimedeanFactorProduct l z) :=
  Differentiable.fun_finsetProd fun i _ => (differentiable_inverseComplexGammaFactor _).comp (by fun_prop)
theorem dualArchimedeanFactorProduct_ne_zero (l : Fin n → ℤ) (z) : DualArchimedeanFactorProduct l z ≠ 0 := by
  refine prod_ne Finset.univ (f := fun i s => iC (l i) (1 - s - z i)) (fun i => (differentiable_inverseComplexGammaFactor _).comp (by fun_prop)) fun i e => ?_
  have := congrFun e (-z i)
  simp only [sub_neg_eq_add, add_sub_cancel_right, Pi.zero_apply] at this
  exact inverseComplexGammaFactor_ne_zero (by simp) this
section
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
theorem infinityType_trivial_heckeCharacter : ArchimedeanWhittakerTheory.HasHeckeInfinityType (Hecke.one K) (fun _ => 0) (fun _ => 0) 0 fun w => (((0 : CP K → ℝ) w : ℝ) : ℂ) * Complex.I := fun x => by
  simp [Hecke.one, chC]
theorem wv0 : wv (0 : CP K → ℝ) = 1 := funext fun x => by simp [wv, lw]
theorem unitary_trivial_hecke : ArchimedeanWhittakerTheory.UHe (Hecke.one K) := fun x => by simp [Hecke.one]
end
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsTotallyComplex k] {j : ℕ}
def ap (l : CP k → Fin (1 + 1 + j) → ℤ) (z : CP k → Fin (1 + 1 + j) → ℂ) (W : CP k → LF (1 + 1 + j)) (l1 : 1 ≤ 1 + 1 + j)
    (v : CP k) (s : ℂ) : ℂ := MellinIntegral ηC LC (om l1 (W v)) (s - ee j) * ArchimedeanFactorProduct (l v) (z v) s
def bp (l : CP k → Fin (1 + 1 + j) → ℤ) (z : CP k → Fin (1 + 1 + j) → ℂ) (g : CP k → LF 1) (v : CP k) (s : ℂ) : ℂ :=
  MellinIntegral ηC LC (fun r => g v (sc r)) (1 - s - ee j) * DualArchimedeanFactorProduct (l v) (z v) s
theorem twisted_product_identity (Hi : ArchimedeanWhittakerTheory.HeckeCharacterCuspInduced) {π : Cusp k (Fin (1 + 1 + j))} {e u l z w W0} (B : Base π w W0) (uπ : π.Unitary) (I : Ind π e u l z)
    {W : CP k → LF (1 + 1 + j)} {g : CP k → LF 1} {Θ : CP k → (Fin j → Fin 1 → ℂ) → ℝ} {Ω} {z0 : ℂ} (o2 : Nar z0 Ω)
    (p : ∀ v, IsAdmissibleOperatorImage π w v (W v)) (q : ∀ v, Bump Ω (g v)) (t1 : ∀ v, Continuous (Θ v)) (t2 : ∀ v, HasCompactSupport (Θ v))
    (t3 : ∀ v x, 0 ≤ Θ v x) (t4 : ∀ v, Θ v 0 = 1)
    (r : ∀ v h x, W v (τ (bl _ h x * wm ℂ _ 1)) = g v h * Θ v x) (l1 : 1 ≤ 1 + 1 + j) {x₀ : ℝ}
    (dM : ∀ v, DifferentiableOn ℂ (MellinIntegral ηC LC (om l1 (W v))) {s | x₀ < s.re})
    (dT : ∀ v, Differentiable ℂ (MellinIntegral ηC LC fun r => g v (sc r)))
    {χ : Hecke k} (hu : ArchimedeanWhittakerTheory.UHe χ) {e' u'} {t : CP k → ℝ} (h : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ e' u' 0 fun w => (t w : ℂ) * Complex.I) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ s in lR, ∏ v, ap l z W l1 v (s + t v * Complex.I) = c * ∏ v, bp l z g v (s + t v * Complex.I) := by
  obtain ⟨uχ, Iχ⟩ := Hi k χ _ _ _ _ hu h
  have f1 := fac_tw uχ h
  obtain ⟨a₁, b₁, Ga⟩ := Main.fe k _ 1 π χ.cusp (by omega) one_pos uπ uχ
  have G := Ga π χ.cusp uπ uχ (Main.facEx k _ π true (by omega) uπ).2.1 (Main.facEx k 1 χ.cusp true one_pos uχ).2.1
  obtain ⟨c₃, c3, gj⟩ := Main.gj0 k _ π χ.cusp e u l z _ _ _ _ a₁ b₁ (by omega) uπ uχ I Iχ G
  have G' := gam_iff.1 G
  obtain ⟨D⟩ := exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ (by omega) one_pos uπ uχ
  obtain ⟨a, c₀, da, a0, c0, tw⟩ := twist B uπ D uχ f1 G' o2 p q t1 t2 t3 t4 r l1
  have gjj : ∀ s, a₁ s * ∏ w, DualArchimedeanFactorProduct (l w) (z w) (s + t w * Complex.I) = c₃ * b₁ s * ∏ w, ArchimedeanFactorProduct (l w) (z w) (s + t w * Complex.I) := fun s => by
    have e1 : ∀ w, DualArchimedeanFactorProduct (l w) (z w) (s + t w * Complex.I) = ∏ i, iC (l w i) (1 - s - (z w i + t w * Complex.I)) := fun w =>
      Finset.prod_congr rfl fun i _ => by rw [show 1 - (s + t w * Complex.I) - z w i = 1 - s - (z w i + t w * Complex.I) by ring]
    have e2 : ∀ w, ArchimedeanFactorProduct (l w) (z w) (s + t w * Complex.I) = ∏ i, iC (l w i) (s + (z w i + t w * Complex.I)) := fun w =>
      Finset.prod_congr rfl fun i _ => by rw [show s + t w * Complex.I + z w i = s + (z w i + t w * Complex.I) by ring]
    simp only [e1, e2]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero] using gj s
  have key := tw_abs (σ := x₀ + (ee j).re) (X := fun s => ∏ v, MellinIntegral ηC LC (om l1 (W v)) (s - ee j + t v * Complex.I))
    (Y := fun s => ∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (1 - s - ee j + -(t v * Complex.I)))
    (P := fun s => ∏ w, ArchimedeanFactorProduct (l w) (z w) (s + t w * Complex.I)) (R := fun s => ∏ w, DualArchimedeanFactorProduct (l w) (z w) (s + t w * Complex.I))
    da a0 G'.2.1 G'.2.2.2.1 c3
    (DifferentiableOn.fun_finsetProd fun v _ => (dM v).comp (by fun_prop) fun s hs => by
      have hs : x₀ + (ee j).re < s.re := hs
      show x₀ < (s - ee j + t v * Complex.I).re
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith)
    (Differentiable.fun_finsetProd fun v _ => (dT v).comp (by fun_prop))
    (Differentiable.fun_finsetProd fun v _ => (differentiable_Aq _ _).comp (by fun_prop))
    (Differentiable.fun_finsetProd fun v _ => (differentiable_Bq _ _).comp (by fun_prop)) tw gjj
  refine ⟨c₀ / c₃, div_ne_zero c0 c3, ev_lR.2 ⟨x₀ + (ee j).re, fun s hs => ?_⟩⟩
  have := key s hs
  simp only [ap, bp, Finset.prod_mul_distrib]
  rw [show (∏ v, MellinIntegral ηC LC (om l1 (W v)) (s + t v * Complex.I - ee j)) = ∏ v, MellinIntegral ηC LC (om l1 (W v)) (s - ee j + t v * Complex.I) from
    Finset.prod_congr rfl fun v _ => by rw [show s + t v * Complex.I - ee j = s - ee j + t v * Complex.I by ring],
    show (∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (1 - (s + t v * Complex.I) - ee j)) =
      ∏ v, MellinIntegral ηC LC (fun r => g v (sc r)) (1 - s - ee j + -(t v * Complex.I)) from
    Finset.prod_congr rfl fun v _ => by rw [show 1 - (s + t v * Complex.I) - ee j = 1 - s - ee j + -(t v * Complex.I) by ring]]
  exact this
theorem local_functional_equation (S : Sep) (Hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (Hi : ArchimedeanWhittakerTheory.HeckeCharacterCuspInduced) : ComplexPlaceLocalFunctionalEquation := by
  intro k _ _ n h π e u l z w W0 v x uπ I B
  obtain ⟨j, rfl⟩ : ∃ j, n = 1 + 1 + j := ⟨n - 2, by omega⟩
  have l1 : 1 ≤ 1 + 1 + j := by omega
  obtain ⟨Ω, o1, o2⟩ := exists_mem_nhds_one_nar (1 - x - ee j)
  choose W g Θ p q t1 t2 t3 t4 r using fun v => B.exists_dual_kirillov_local_vector WhittakerEstimates.kirillovOneComplexPlace_holds v o1
  have bm := fun v => differentiable_mellin_mul_and_ne_zero o2 (q v) (g := fun _ => 1) measurable_const (C := 1) fun _ => ⟨one_pos, le_rfl⟩
  simp only [Complex.ofReal_one, mul_one] at bm
  have cs : ∀ v, HasCompactSupport fun t => g v (sc t) := fun v => HasCompactSupport.intro (o2.1.image ArchimedeanUnfolding₂.det_cont) fun t ht =>
    by_contra fun y => ht ⟨_, ((q v).2.2 _ y).1, det_sc t⟩
  have h0 := infinityType_trivial_heckeCharacter (K := k)
  have u0 := (Hi k (Hecke.one k) _ _ _ _ unitary_trivial_hecke h0).1
  have f0 : SmoothWhittakerFactorisation false (Hecke.one k).cusp 1 := wv0 (K := k) ▸ fac_tw u0 h0
  obtain ⟨D0⟩ := exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ (by omega) one_pos uπ u0
  have ev : ∀ᶠ s in lR, ∀ v, MellinIntegrable ηC LC (om l1 (W v)) s :=
    eventually_all.2 fun v => eventually_mellinIntegrable_om Core0.globalIntegralEntire₂ Eu.euler Core0.cuspidalUnfolding_holds WhittakerEstimates.kirillovOneComplexPlace_holds B D0 f0 (p v)
  obtain ⟨x₀, hx⟩ := ev_lR.1 ev
  have dM : ∀ v, DifferentiableOn ℂ (MellinIntegral ηC LC (om l1 (W v))) {s | x₀ < s.re} := fun v =>
    differentiableOn_mellin_halfPlane continuous_LC zero_lt_LC (continuous_om₂ l1 (B.cont (p v))).measurable fun σ hσ => hx _ (by simpa using hσ) v
  have dT := fun v => (bm v).1
  have dn : Dense (Prod.snd '' {t : (RP k → ℝ) × (CP k → ℝ) | ∃ χ : Hecke k, ArchimedeanWhittakerTheory.UHe χ ∧
      ArchimedeanWhittakerTheory.HasHeckeInfinityType χ (fun _ => 0) (fun w => t.1 w * Complex.I) 0 fun w => t.2 w * Complex.I}) :=
    (Function.Surjective.denseRange Prod.snd_surjective).dense_image continuous_snd (Hd k (fun _ => 0) 0)
  have db : ∀ v, Differentiable ℂ (bp l z g v) := fun v => ((dT v).comp (by fun_prop)).mul (differentiable_Bq _ _)
  have b0 : ∀ v, bp l z g v ≠ 0 := fun v => mul_ne ((dT v).comp (by fun_prop)) (differentiable_Bq _ _) (fun e => (bm v).2 (by
    have := congrFun e x
    simpa using this)) (dualArchimedeanFactorProduct_ne_zero _ _)
  have hA : ∀ v, DifferentiableOn ℂ (ap l z W l1 v) {s | x₀ + (ee j).re < s.re} := fun v =>
    ((dM v).comp (by fun_prop) fun s hs => by
      have hs : x₀ + (ee j).re < s.re := hs
      show x₀ < (s - ee j).re
      simp only [Complex.sub_re]; linarith).mul (differentiable_Aq _ _).differentiableOn
  have hB : ∀ v, ∃ s : ℂ, x₀ + (ee j).re < s.re ∧ bp l z g v s ≠ 0 := fun v => by
    by_contra y
    push Not at y
    exact b0 v (ext_lR (db v) (differentiable_const 0) (ev_lR.2 ⟨x₀ + (ee j).re, fun s hs => y s hs⟩))
  obtain ⟨c, α, c0, E⟩ := S (CP k) (ap l z W l1) (bp l z g) (x₀ + (ee j).re) _ dn
    (fun v => ⟨hA v, (db v).differentiableOn, hB v⟩) (fun t ht => by
      obtain ⟨t', ⟨χ, hu, hi⟩, rfl⟩ := ht
      exact twisted_product_identity Hi B uπ I o2 p q t1 t2 t3 t4 r l1 dM dT hu hi) v
  refine ⟨W v, p v, fun s => c * Complex.exp (α * s) * MellinIntegral ηC LC (fun r => g v (sc r)) (1 - s - ee j), ?_,
    fun a => hasExponentialStripGrowth_exp_mul_of_bounded (norm_Mel_bounded_on_strip ((q v).1.comp sc_cont) (cs v)) c α (ee j) a, ?_, ev_lR.2 ⟨x₀ + (ee j).re, fun s hs => ?_⟩⟩
  · exact ((differentiable_const _).mul (Complex.differentiable_exp.comp (by fun_prop))).mul ((dT v).comp (by fun_prop))
  · exact mul_ne_zero (mul_ne_zero c0 (Complex.exp_ne_zero _)) (bm v).2
  · have := E s hs
    simp only [ap, bp, ArchimedeanFactorProduct, DualArchimedeanFactorProduct] at this
    rw [show (((1 + 1 + j : ℕ) : ℂ) - 1) / 2 = ee j by simp [ee]]
    rw [this]; ring
theorem t1 : RankinSelbergTheory.PoleAnalysis.T1 := fun S _ Hd Hi => local_functional_equation S Hd Hi
end RankinSelbergTheory.PoleAnalysis.P1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleEstimates
open scoped Classical ComplexOrder Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ A1
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Function (update)
theorem closed (Av : CuspidalMeasureAveraging) (Hi : ArchimedeanWhittakerTheory.HeckeCharacterCuspInduced) : Closed := by
  intro K _ _ _ n h π w W0 v F y u B hF H
  obtain ⟨j, rfl⟩ : ∃ j, n = 1 + 1 + j := ⟨n - 2, by omega⟩
  obtain ⟨u', ind⟩ := Hi K (Hecke.one K) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun x => by simp [Hecke.one]) (fun x => by simp [Hecke.one, chR, chC])
  have f1 := fac_one Main.facEx u' (e := fun _ => 0) ind
  obtain ⟨D⟩ := C4.exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ (by omega) one_pos u u'
  obtain ⟨μ, Df, φ', Wf, W, Ξ, hμ, hD, au, ⟨r, B', mg⟩, adm, lv, rfl, fr, key⟩ :=
    setup Eu.euler Core0.cuspidalUnfolding_holds WhittakerEstimates.kirillovOneComplexPlace_holds B D f1 h v y hF
  have hI := Core0.globalIntegralEntire₂
  obtain ⟨φ₀, s0, e0'⟩ := B.all lv Wf adm
  have e0 : PartialWhittakerCoefficient (χb K true) 1 φ₀ = pW (pr (update W v (W v))) Wf := by rwa [Function.update_eq_self]
  obtain ⟨Ω, o1, o2⟩ := exists_mem_nhds_one_nar y
  obtain ⟨Fs, fs, lvs, bs, es⟩ := B.exists_kirillov_bump_of_oneComplexPlace WhittakerEstimates.kirillovOneComplexPlace_holds v o1
  have bm := differentiable_mellin_mul_and_ne_zero o2 bs (g := fun _ => 1) measurable_const (C := 1) fun _ => ⟨one_pos, le_rfl⟩
  simp only [Complex.ofReal_one, mul_one] at bm
  have oms : om h.le Fs = fun t => fs (sc t) := funext fun t => es _
  have lvu : ∀ u, IsAdmissibleOperatorImage π w u (update W v Fs u) := fun u => by
    by_cases e : u = v
    · subst e; simpa using lvs
    · simpa [e] using lv u
  obtain ⟨φs, ss, es'⟩ := B.all lvu Wf adm
  let I : (G K (1 + 1 + j) → ℂ) → ℂ → ℂ := fun φ s => GlobalRankinSelbergIntegral₂ h.le (χb K true) μ Df φ φ' (s + ee j)
  have dI : ∀ φ, IsSmoothBoundedCuspidal φ → Differentiable ℂ (I φ) := fun φ hφ => by
    obtain ⟨U, Uo, Uf⟩ := hφ.lev
    obtain ⟨k, C, hC⟩ := hI K 1 (1 + 1 + j) h true U μ Df r 0 0 one_pos Uo hμ hD
    obtain ⟨Bb, hB⟩ := hφ.bd k
    exact (hC φ Bb φ' B' hφ Uf hB au mg).1.comp (by fun_prop)
  have ks := key Fs φs (B.cont lvs) ss es'
  have k0 := key (W v) φ₀ (B.cont (lv v)) s0 e0
  have dM : Differentiable ℂ (MellinIntegral ηC LC (om h.le Fs)) := by rw [oms]; exact bm.1
  have My : MellinIntegral ηC LC (om h.le Fs) y ≠ 0 := by rw [oms]; exact bm.2
  refine closeC (Is := I φs) (Ms := MellinIntegral ηC LC (om h.le Fs)) (I0 := I φ₀) (dI _ ss) dM (dI _ s0) ?_ My ?_ ?_
  · intro z
    obtain ⟨s, a, b⟩ := ((fr _ dM fun e => My (congrFun e y)).and_eventually ks).exists
    exact a (b.symm.trans (congrFun z s))
  · filter_upwards [ks, k0] with s z1 z2
    show _ * I φs s = _ * I φ₀ s
    simp only [I, z1, z2]
    ring
  · intro ε ε0
    obtain ⟨U, Uo, Uf⟩ := s0.lev
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = y.re + (ee j).re - 1 := ⟨_, rfl⟩
    obtain ⟨k, C, hC⟩ := hI K 1 (1 + 1 + j) h true U μ Df r x₀ (x₀ + 2) one_pos Uo hμ hD
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / ((|C| + 1) * (|B'| + 1)) := ⟨_, rfl⟩
    have den : 0 < (|C| + 1) * (|B'| + 1) := by positivity
    have ε'0 : 0 < ε' := by rw [hε']; positivity
    obtain ⟨B₁, hB₁⟩ := s0.bd (k + 1)
    obtain ⟨δ, δ0, hδ⟩ := rightDerivativesBounded_translate_sub s0.sm hB₁ ε'0
    have cj : Continuous fun p : GL (Fin (1 + 1 + j)) ℂ => ‖rI (jC v p : G K (1 + 1 + j)).1 - 1‖ :=
      (((isEmbedding_rI.continuous).comp (continuous_fst.comp continuous_jC)).sub continuous_const).norm
    have oΩ : {p : GL (Fin (1 + 1 + j)) ℂ | ‖rI (jC v p : G K (1 + 1 + j)).1 - 1‖ < δ} ∈ 𝓝 1 :=
      (isOpen_lt cj continuous_const).mem_nhds (by simpa using δ0)
    obtain ⟨m, Cc, pm, cC, sC, zC, hol⟩ := H _ oΩ
    have hε : ∀ p ∈ Cc, RightDerivativesBounded₂ k ε' fun g => φ₀ (g * jC v p) - φ₀ g := fun p hp => hδ _ (sC hp)
    obtain ⟨a1, a2, a3, a4, a5⟩ := near v s0 Uf cC zC hε
    have lvm : IsAdmissibleOperatorImage π w v (fun x => ∫ p, W v (x * p) ∂m) := (lv v).op (Av K _ π v m Cc pm cC zC)
    have km := key _ _ (B.cont lvm) a1 (partialWhittakerCoefficient_average v s0 e0 cC zC)
    refine ⟨I fun g => ∫ p, φ₀ (g * jC v p) ∂m, _, dI _ a1, hol, ?_, fun s hs => ?_⟩
    · filter_upwards [ks, km] with s z1 z2
      have e : MellinIntegral ηC LC (fun t => ∫ p, W v (aT h.le t * p) ∂m) s = MellinIntegral ηC LC (om h.le fun x => ∫ p, W v (x * p) ∂m) s := rfl
      rw [e]
      show _ * I φs s = _ * I _ s
      simp only [I, z1, z2]
      ring
    · have hs0 : |s.re - y.re| ≤ 1 := by
        have := Complex.abs_re_le_norm (s - y)
        rw [Complex.sub_re] at this
        rwa [show ‖s - y‖ = 1 by simpa [dist_eq_norm] using hs] at this
      obtain ⟨l1, l2⟩ := abs_le.1 hs0
      have hs1 : x₀ ≤ (s + ee j).re := by rw [Complex.add_re, hx₀]; linarith
      have hs2 : (s + ee j).re ≤ x₀ + 2 := by rw [Complex.add_re, hx₀]; linarith
      obtain ⟨Ba, hBa⟩ := a1.bd k
      obtain ⟨Bo, hBo⟩ := s0.bd k
      have b1 := ((hC _ Ba φ' B' a1 a2 hBa au mg).2 _ hs1 hs2).2
      have b0 := ((hC _ Bo φ' B' s0 Uf hBo au mg).2 _ hs1 hs2).2
      have b2 := ((hC _ ε' φ' B' a3 a4 a5 au mg).2 _ hs1 hs2).1
      rw [globalRankinSelbergIntegral_sub_left h.le (L2.ps_χb true) μ Df a1.cont s0.cont φ' _ b1 b0] at b2
      show ‖I φ₀ s - I _ s‖ ≤ ε
      rw [norm_sub_rev]
      refine b2.trans ?_
      have e1 : C * ε' * B' ≤ |C| * ε' * |B'| := by
        calc C * ε' * B' ≤ |C * ε' * B'| := le_abs_self _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_pos ε'0]
      have e2 : ε = (|C| + 1) * (|B'| + 1) * ε' := by rw [hε']; field_simp
      rw [e2]
      refine e1.trans ?_
      nlinarith [abs_nonneg C, abs_nonneg B', mul_nonneg (abs_nonneg C) ε'0.le, mul_nonneg (abs_nonneg B') ε'0.le]
theorem t7 : T7 := fun A _ Hi => closed A Hi
end RankinSelbergTheory.PoleAnalysis.PoleEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (UniT supA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR emb)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n m j : ℕ}
theorem det_cont' : Continuous (GeneralLinearGroup.det : GL (Fin m) ℂ → ℂˣ) := Units.isEmbedding_val₀.continuous_iff.2
  (show Continuous fun g : GL (Fin m) ℂ => g.val.det from Continuous.matrix_det (by fun_prop))
theorem continuous_placeProduct {W : CP K → LF m} (h : ∀ u, Continuous (W u)) : Continuous (pr W) :=
  continuous_finsetProd _ fun v _ => (h v).comp ((continuous_apply v).comp continuous_snd)
theorem glob {ρ : Cusp K (Fin n)} {π : Cusp K (Fin m)} {w W0} (B : Base ρ w W0) (D : C4.Dat ρ π) (hm : 1 ≤ m) (l : m < n)
    {ν} (S : IsUnipotentQuotientMeasure hm ν) {R : CP K → LF n} (lv : ∀ u, IsAdmissibleOperatorImage ρ w u (R u)) {W : CP K → LF m} (f2 : SmoothWhittakerFactorisation false π (pr W))
    (wc : ∀ u, Continuous (W u)) (wN : ∀ v u, UniT u → ∀ g, W v (u * g) = c1 false u * W v g) {P Pd ε}
    (J : IsLocalFactorData ρ π P Pd ε) {f : ℂ → ℂ} (lf : LfK P 1 f) : ∃ (I : ℂ → ℂ) (c : ℂ), Differentiable ℂ I ∧ c ≠ 0 ∧ ∀ᶠ s in lR,
      I s = c * (∏ u, MellinIntegral ν DetLocalFactor (fun g => R u (emb l.le g) * W u g) (s - ((n : ℂ) - m) / 2)) * f s := by
  have := S.sig
  obtain ⟨c', c0', k⟩ := global_integral_eq_arch_mul_euler Core0.globalIntegralEntire₂ Eu.euler hm l D.g (S.sec K)
  obtain ⟨E, hE⟩ := (D.ep (by omega) hm J).1
  obtain ⟨I, dI, eI⟩ := sum_abs (ok := C4.okJ ρ π) (Z := fun v x => PsiJ (psi v) 0 x.1 x.2) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v)) (Ψ := fun s => c' * ∫ x, ArchimedeanIntegrand l.le (pr R) (pr W) s x ∂_) hE (fun v => by
      obtain ⟨ι, _, W, W', a, b⟩ := sum_zetaIntegral_lFactor_of_lt (D.g v) l (C4.le_lt l (J v))
      exact ⟨ι, inferInstance, fun i => (W i, W' i), a, b.mono fun s h => h.1⟩) (fun v hv => ⟨(D.w v hv).1, (D.w' v hv).1⟩)
    ((D.valJ (by omega) hm J l).mono fun s h v hv => (h v hv).1) fun X o z => by
      obtain ⟨φ', A⟩ := aut_of (m := n) Core0.cuspidalUnfolding_holds hm (fun p => (D.g' p).inv) f2
        (D.adm' (fun v => (o v).2) fun v hv => congrArg Prod.snd (z v hv))
      obtain ⟨I, d, y⟩ := k _ _ (B.all lv) (continuous_placeProduct wc) (fun u hu g => by
        simp only [pr, unipotentCharacter_eq_prod, Prod.snd_mul, Pi.mul_apply, wN _ _ (hu.2 _), Finset.prod_mul_distrib]) _ _ _
        (D.adm (fun v => (o v).1) fun v hv => congrArg Prod.fst (z v hv)) A
      exact ⟨I, d, y.mono fun s h => h.1⟩
  refine ⟨I, c', dI, by exact_mod_cast c0'.ne', (eI.and (C4.eventually_eq_of_isFinitePart hE lf)).mono fun s z => ?_⟩
  rw [z.1, z.2, Pi.one_apply, one_mul]
  congr 2
  have e : ∀ x : ArchimedeanGL₃ K m, ArchimedeanIntegrand l.le (pr R) (pr W) s x =
      ∏ u, R u (emb l.le (x.2 u)) * W u (x.2 u) * (DetLocalFactor (x.2 u) : ℂ) ^ (s - ((n : ℂ) - m) / 2) := fun x => by
    simp only [ArchimedeanIntegrand, pr, archimedeanEmbedding_snd, adI_cpow_eq_prod_norm_det_sq_cpow, Finset.prod_mul_distrib]; rfl
  simp only [e]
  refine (integral_map continuous_complexPlacesEmbedding.measurable.aemeasurable (Continuous.aestronglyMeasurable (continuous_finsetProd _ fun u _ =>
    ((((B.cont (lv u)).comp (emb_cont' l.le)).mul (wc u)).mul (continuous_ofReal_cpow_of_pos (continuous_LC.comp det_cont') (fun _ => zero_lt_LC _) _)).comp
      ((continuous_apply u).comp continuous_snd)))).trans ?_
  exact integral_fintype_prod_eq_prod fun u g => R u (emb l.le g) * W u g * (DetLocalFactor g : ℂ) ^ (s - ((n : ℂ) - m) / 2)
theorem hasRapidDecay_of_localVector (De : Dec) (h : 1 < n) {π : Cusp K (Fin n)} {w W0 v F} (B : Base π w W0) (a : IsAdmissibleOperatorImage π w v F) : HasRapidDecay (om h.le F) := fun N =>
  let ⟨C, b⟩ := De K n h π w W0 v F B a {1} isCompact_singleton N
  ⟨C, fun t => (by simpa only [mul_one] using b t 1 rfl : ‖F (aT h.le t)‖ ≤ _)⟩
set_option maxHeartbeats 1000000 in
theorem asm : Asm := by
  intro FE GB MB EN Ot Lo Ep Fl AC AM De Cl k _ _ n m ρ π e u l z e' u' l' z' v x y P Pd ε f hm hn U U' I I' o o' J df lf
  obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - m - 1, by omega⟩
  have h1 : 1 < m + 1 + j := by omega
  by_contra f0
  obtain ⟨w, W0, B⟩ := ex_base Main.facEx (WhittakerModels.factorizableArchWhittaker Main.sc) (by omega) U
  obtain ⟨w', W0', B'⟩ := ex_base Main.facEx (WhittakerModels.factorizableArchWhittaker Main.sc) (by omega) U'
  obtain ⟨D⟩ := C4.exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ (by omega) (by omega) U U'
  obtain ⟨F₀, a₀, D₀, d1, d2, d3, d4⟩ := FE k _ h1 ρ e u l z w W0 v x U I B
  obtain ⟨F, a, D₁, e1, e2, e3, e4⟩ := FE k _ hm π e' u' l' z' w' W0' v y U' I' B'
  have p₀ := GB _ _ _ _ _ _ _ d1 d2 d3 o d4
  refine not_hol (GB _ _ _ _ _ _ _ e1 e2 e3 o' e4) (Cl k m hm π w' W0' v F _ U' B' a fun Ω hΩ => ?_)
  generalize hx : x - (((m + 1 + j : ℕ) : ℂ) - 1) / 2 = x' at p₀
  generalize hy : y - ((m : ℂ) - 1) / 2 = y'
  obtain ⟨η, C, ηc, ηi, ηb⟩ := MB _ x' (max (-x'.re) (1 - (y' + x').re)) (continuous_om₂ _ (B.cont a₀)) (hasRapidDecay_of_localVector De h1 B a₀) p₀
    (le_max_left _ _)
  have a₁ := a₀.op (AC k _ h1.le ρ v η ηc ηi)
  obtain ⟨ε2, εa, εu⟩ := Ep m
  have cj : Continuous fun g => eps m * g * eps m := by fun_prop
  obtain ⟨Ω₁, o1, o2, o3⟩ := local_compact_nhds (cj.continuousAt.preimage_mem_nhds (x := 1) (by simpa [ε2] using hΩ))
  obtain ⟨ν, S⟩ := EN m hm.le
  obtain ⟨Φ, pp, Z, Lz⟩ := Lo k _ m hm.le hn ρ w W0 v B Ω₁ o1
  obtain ⟨F', a', q'⟩ := Lz _ a₁
  obtain ⟨μ, c, μ1, μ2, c0, li⟩ := loc_int hm.le hn.le S o3 Z
  have i1 : IsProbabilityMeasure (μ.map fun g => eps m * g * eps m) := Measure.isProbabilityMeasure_map cj.aemeasurable
  have i2 := o3.image cj
  have i3 : (μ.map fun g => eps m * g * eps m) ((fun g => eps m * g * eps m) '' Ω₁)ᶜ = 0 := by
    rw [Measure.map_apply cj.measurable i2.measurableSet.compl]
    exact measure_mono_null (fun g hg b => hg ⟨g, b, rfl⟩) μ2
  refine ⟨_, _, i1, i2, image_subset_iff.2 o2, i3, ?_⟩
  have a₂ := a.op (AM k m π v _ _ i1 i2 i3)
  refine hol_rem (A := om h1.le _) (V := om hm.le _) (continuous_om₂ _ (B.cont a₁)).measurable (continuous_om₂ _ (B'.cont a₂)).measurable
    (hasRapidDecay_of_localVector De hm B' a₂) (fun t => by simpa only [om, ← aT.eq_1, ← aT_mul] using ηb t) (le_max_right _ _) ?_
  have lw : ∀ u, IsAdmissibleOperatorImage π w' u (update w' v F u) := fun u => by
    by_cases e : u = v
    · subst e; simpa using a
    · simpa [e] using isAdmissibleOperatorImage_self
  let W : CP k → LF m := fun u g => update w' v F u (eps m * g * eps m)
  have wc : ∀ u, Continuous (W u) := fun u => (B'.cont (lw u)).comp cj
  have wN : ∀ v u, UniT u → ∀ g, W v (u * g) = c1 false u * W v g := fun v u hu g => by
    simp only [W]
    rw [← (εu u hu).2, ← lvN B' (lw v) (εu u hu).1]
    congr 1
    simp only [mul_assoc, ← mul_assoc (eps m) (eps m), ε2, one_mul]
  generalize he : (((m + 1 + j : ℕ) : ℂ) - m) / 2 = e₀
  choose Ωu ou Ot using fun u => Ot m hm.le ν S (W u) (x + y - e₀) (wc u)
  choose R g r1 r2 r3 r4 r5 r6 using fun (u : {u // u ≠ v}) =>
    exists_kirillov_local_vector B u.1 (ou u.1 (by simp [W, u.2, ε2, B'.one]) (wN u))
  have ot := fun u : {u // u ≠ v} => Ot u.1 _ _ (g u) (r2 u) (r3 u) (r4 u) (r5 u)
  let R' : CP k → LF (m + 1 + j) := fun u => if h : u = v then F' else R ⟨u, h⟩
  obtain ⟨I, c', dI, c0', eI⟩ := glob B D hm.le hn S (R := R') (W := W) (fun u => by
    by_cases h : u = v
    · subst h; simpa [R'] using a'
    · simpa [R', h] using r1 ⟨u, h⟩) (Fl k m π _ (B'.all lw)) wc wN (C4.areFiniteLocalFactors_iff_isLocalFactorData.1 J) lf
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = m - 1 + e₀ := ⟨_, rfl⟩
  have xy : y' + x' + b = x + y := by rw [hb, ← hx, ← hy, ← he]; push_cast; ring
  let T : {u // u ≠ v} → ℂ → ℂ := fun u => MellinIntegral ν DetLocalFactor fun h => g u h * W u h
  refine hol_div (p := fun s => I (s + b)) (q := fun s => c' * c * (∏ u, T u (s + b - e₀)) * f (s + b)) (dI.comp (by fun_prop))
    (((Differentiable.fun_finsetProd fun u _ => (ot u).1.comp (by fun_prop)).const_mul _).mul (df.comp (by fun_prop)))
    (by
      rw [xy]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero c0' (by exact_mod_cast c0.ne'))
        (Finset.prod_ne_zero_iff.2 fun u _ => (ot u).2)) f0) ?_
  filter_upwards [(lR_add b).eventually eI, ev_lR.2 ⟨0, fun s h => h⟩] with s e1 hs
  have := li _ F' (W v) (B.cont a₁) (wc v) (fun u hu => lvN B a₁ hu) (wN v) q' (hasRapidDecay_of_localVector De h1 B a₁) (fun N => by
    obtain ⟨C, b⟩ := De k m hm π w' W0' v F B' a _ i2 N
    exact ⟨C, fun t p hp => by simpa [W, ← mul_assoc, εa] using b t _ ⟨p, hp, rfl⟩⟩) s hs
  rw [e1, he, Fintype.prod_eq_mul_prod_subtype_ne _ v]
  have e5 : ∏ u : {u // u ≠ v}, MellinIntegral ν DetLocalFactor (fun g => R' u (emb hn.le g) * W u g) (s + b - e₀) = ∏ u, T u (s + b - e₀) :=
    Finset.prod_congr rfl fun u _ => by simp only [R', dif_neg u.2, T, r6]
  have e6 : ∀ t, om hm.le (fun g => ∫ p, F (g * p) ∂(μ.map fun g => eps m * g * eps m)) t = ∫ p, W v (aT hm.le t * p) ∂μ := fun t => by
    refine (integral_map (f := fun p => F (aT hm.le t * p)) cj.aemeasurable
      ((B'.cont a).comp (by fun_prop)).aestronglyMeasurable).trans ?_
    simp [W, ← mul_assoc, εa]
  rw [e5]
  simp only [e6, R', dif_pos]
  generalize ∏ u, T u (s + b - e₀) = τ
  rw [show s + b - e₀ = s + m - 1 by rw [hb]; ring, this]
  ring
end RankinSelbergTheory.PoleAnalysis
end
end
section
namespace RankinSelbergTheory.PoleAnalysis
theorem poleG2_of (h : T7) : PoleG2 :=
  have ⟨a, b, c, d, e⟩ := ConjugateAdditiveCharacters.t6
  asm (P1.t1 HalfPlaneSeparation.t2.1 c ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd) HalfPlaneSeparation.t2.2 ComplexMellinTransform.t3 PoleAnalysisTranslates.t4.1 PoleAnalysisTranslates.t4.2 MirabolicBlockInduction.t5 d e a b c (h b c ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd)
end RankinSelbergTheory.PoleAnalysis
end
section
theorem RankinSelbergTheory.PoleAnalysis.poleG2 : RankinSelbergTheory.PoleAnalysis.PoleG2 := RankinSelbergTheory.PoleAnalysis.poleG2_of RankinSelbergTheory.PoleAnalysis.PoleEstimates.t7
end
