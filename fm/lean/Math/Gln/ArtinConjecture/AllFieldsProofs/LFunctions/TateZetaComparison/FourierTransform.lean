import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransformStatement
import Gln.ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.LocalFourierInversion.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open ArtinSoluble.Z.K (psi idem)
open ArtinAllFieldsLemmas.LocalFourierInversion
open scoped Classical

namespace ArtinAllFieldsLemmas.TateFourierTransformComparison
variable {K : Type} [Field K] [NumberField K] {w : ArtinSoluble.Z.K.Pl K}
local notation3 "Kw" => HeightOneSpectrum.adicCompletion K w

theorem std_eq {ψ : AddChar (LocalCorrespondence.lf w).K Circle} (h : ArtinSoluble.Z.IsStdPsi w ψ) (x : Kw) :
    ((ψ x : Circle) : ℂ) = chi w x := by
  let U : Set (ArtinSoluble.Z.K.Af K) := (fun z => z * (1 - idem {w})) ⁻¹' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (ArtinSoluble.Z.K.Af K))
  let C : Set (ArtinSoluble.Z.K.Af K) := {z | ((ψ (ArtinSoluble.Z.K.Ad.ev w z) : Circle) : ℂ) = psi K (idem {w} * z)}
  have cl : IsClosed C := by
    refine isClosed_eq ?_ (ArtinSoluble.Z.K.Ad.psi_spec.1.continuous.comp (continuous_const_mul _))
    exact continuous_subtype_val.comp (h.1.comp (RestrictedProduct.continuous_eval w))
  have sub : U ⊆ C := ArtinSoluble.Z.K.Ad.of_dense ArtinSoluble.Z.K.denseRange_algebraMap
    (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage (continuous_mul_const _)) cl fun a ha => by
      have e : idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) a + algebraMap K _ a * (1 - idem {w}) = algebraMap K _ a := by ring
      have q := congrArg (psi K) e
      rw [AddChar.map_add_eq_mul, ArtinSoluble.Z.K.Katz.psi_eq_one_of_integral ha, mul_one, ArtinSoluble.Z.K.Ad.psi_spec.2] at q
      show ((ψ (algebraMap K Kw a) : Circle) : ℂ) = _
      rw [q, h.2 a fun u hu => ?_, Circle.coe_exp]
      · show Complex.exp _ = Complex.exp _
        congr 1
        push_cast
        ring
      · have := ha u
        simp [ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem, hu] at this
        exact (ArtinSoluble.Z.K.Ad.v_alg a).symm.trans_le this
  have m : sg w x ∈ U := by
    show sg w x * (1 - idem {w}) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K
    rw [singleAdele_mul, single_mem_ints_iff_valuation_le_one]
    simp [ArtinSoluble.Z.K.Ad.ev_idem]
  have := sub m
  simpa [C, eval_single_self₂, idem_mul, chi_apply] using this

local instance msK' : MeasurableSpace Kw := borel _
local instance bsK' : BorelSpace Kw := ⟨rfl⟩

theorem haar_scalar (μ : Measure Kw) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ h : Kw → ℂ, ArtinAllFieldsProofs.Z.IsLocalSchwartz w h → ∫ x, h x ∂μ = (c : ℂ) * I w h :=
  ⟨(μ.addHaarScalarFactor (mu w) : NNReal), NNReal.coe_nonneg _, fun h s => by
    have iμ : Integrable h μ := s.1.continuous.integrable_of_hasCompactSupport s.2
    have r (g : ℂ → ℝ) (hg : Continuous g) (g0 : g 0 = 0) :
        ∫ x, g (h x) ∂μ = (μ.addHaarScalarFactor (mu w) : NNReal) * ∫ x, g (h x) ∂(mu w) :=
      (Measure.integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport μ (mu w) (hg.comp s.1.continuous)
        (s.2.comp_left g0)).trans (by simp [NNReal.smul_def])
    rw [← integral_re_add_im iμ, I, ← integral_re_add_im (integrable s)]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex]
    rw [r _ Complex.continuous_re Complex.zero_re, r _ Complex.continuous_im Complex.zero_im]
    simp
    ring⟩

theorem real_eq (μ : Measure Kw) {S : Set Kw} (o : IsOpen S) :
    (μ.real S : ℂ) = ∫ x, S.indicator (fun _ => (1 : ℂ)) x ∂μ := by
  rw [integral_indicator_const _ o.measurableSet, Complex.real_smul, mul_one]

theorem vol_dual {D : Kw} (D0 : D ≠ 0) (vD : Valued.v D = WithZero.exp (-(delta w : ℤ))) :
    I w (one w D⁻¹) = (Ideal.absNorm w.asIdeal : ℂ) ^ delta w := by
  have h : I w (one w D⁻¹) * I w (one w D) = 1 := by
    rw [← one_mul_one (inv_ne_zero D0) D0, inv_mul_cancel₀ D0, one_one]
  have vD1 : Valued.v D ≤ 1 := by
    rw [vD, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have hT : ∀ x, x ∈ ball w D ↔ Valued.v x ≤ WithZero.exp (-(delta w : ℤ)) := fun x => by
    rw [mem_ball, map_mul, map_inv₀, ← vD, inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 D0)), mul_one]
  have hd := index_ball (ball_open D) (fun x hx => ((hT x).1 hx).trans (vD ▸ vD1))
  rw [relIndex_ball w (delta w) _ hT] at hd
  push_cast at hd
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hd) (h.trans hd.symm)

theorem scalar_eq (μ : Measure Kw) {c : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ h : Kw → ℂ, ArtinAllFieldsProofs.Z.IsLocalSchwartz w h → ∫ x, h x ∂μ = (c : ℂ) * I w h)
    (self : μ {a | ‖a‖ ≤ 1} * μ {b : Kw | ∀ a : Kw, ‖a‖ ≤ 1 → chi w (a * b) = 1} = 1) :
    c = ArtinSoluble.X.Katz.selfDual (K := K) {w} := by
  obtain ⟨D, D0, vD, hD⟩ := exists_d0 w
  have n1 (a : Kw) : ‖a‖ ≤ 1 ↔ Valued.v a ≤ 1 := Valued.toNormedField.norm_le_one_iff
  have e1 : {a : Kw | ‖a‖ ≤ 1} = (ball w 1 : Set Kw) := Set.ext fun a => by simp [n1, mem_ball]
  have e2 : {b : Kw | ∀ a : Kw, ‖a‖ ≤ 1 → chi w (a * b) = 1} = (ball w D⁻¹ : Set Kw) := Set.ext fun b => by
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_ball, inv_inv, n1, mul_comm _ b]
    exact hD b
  rw [e1, e2] at self
  have s : (μ.real (ball w 1 : Set Kw) : ℂ) * (μ.real (ball w D⁻¹ : Set Kw) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Measure.real, Measure.real, ← ENNReal.toReal_mul, self, ENNReal.toReal_one, Complex.ofReal_one]
  rw [real_eq μ (ball_open _), real_eq μ (ball_open _)] at s
  change (∫ x, one w 1 x ∂μ) * (∫ x, one w D⁻¹ x ∂μ) = 1 at s
  rw [hc _ (localSchwartz_one_of_ne_zero one_ne_zero), hc _ (localSchwartz_one_of_ne_zero (inv_ne_zero D0)), one_one, vol_dual D0 vD] at s
  set d := ArtinSoluble.X.Katz.selfDual (K := K) {w} with hd
  have d0 : 0 ≤ d := by
    rw [hd, ArtinSoluble.X.Katz.selfDual, finprod_mem_singleton]
    positivity
  have N0 : (Ideal.absNorm w.asIdeal : ℂ) ^ delta w ≠ 0 := right_ne_zero_of_mul_eq_one (selfDual_sq (w := w))
  have sq : ((c ^ 2 : ℝ) : ℂ) = ((d ^ 2 : ℝ) : ℂ) := by
    refine mul_right_cancel₀ N0 ?_
    push_cast
    linear_combination s - selfDual_sq (w := w)
  exact (pow_left_inj₀ c0 d0 two_ne_zero).1 (Complex.ofReal_injective sq)

end ArtinAllFieldsLemmas.TateFourierTransformComparison

open ArtinAllFieldsLemmas.TateFourierTransformComparison

theorem ArtinAllFieldsProofs.Z.G.tateHat_holds : ArtinAllFieldsProofs.Z.G.TateHat := by
  unfold ArtinAllFieldsProofs.Z.G.TateHat
  intro K _ _ w D hψ φ hl hk b
  have := D.haar
  have sφ : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fun x => φ (fun _ => x)) :=
    ⟨hl.comp_continuous (continuous_pi fun _ => continuous_id), hk.comp_homeomorph (Homeomorph.funUnique (Fin 1) _).symm⟩
  have s : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fun x => φ (fun _ => x) * chi w (b 0 * x)) :=
    localSchwartz_mul_locallyConstant sφ ((chi_lc w).comp_continuous (continuous_const_mul (b 0)))
  obtain ⟨c, c0, hc⟩ := haar_scalar (w := w) D.dx
  have key : c = ArtinSoluble.X.Katz.selfDual (K := K) {w} := by
    refine scalar_eq D.dx c0 hc ?_
    have e : ∀ a : (LocalCorrespondence.lf w).K, D.ψ a = 1 ↔ chi w a = 1 := fun a => by rw [← std_eq hψ a, Circle.coe_eq_one]
    refine Eq.trans ?_ D.self
    simp only [e, mul_comm]
  rw [fourier_eq sφ, ← key, ← hc _ s, LocalCorrespondence.hat]
  refine (((measurePreserving_funUnique D.dx (Fin 1)).symm _).integral_comp' _).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show φ _ * _ = φ (fun _ => x) * chi w (b 0 * x)
  rw [std_eq hψ, mul_comm (b 0)]
  have e : (MeasurableEquiv.funUnique (Fin 1) (LocalCorrespondence.lf w).K).symm x = fun _ => x := funext fun i => by
    rw [Subsingleton.elim i default]; rfl
  rw [e]
  congr 2
  simp [dotProduct]
