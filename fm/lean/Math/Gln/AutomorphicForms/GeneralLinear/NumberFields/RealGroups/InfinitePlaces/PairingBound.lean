import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SpectralBounds.MatrixCoefficients

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Main.Top
open FormsAsCovers.Infinity FormsAsCovers.Infinity.True.ResonantSeries RamanujanBound.Cusp.Spectrum

namespace Pair

theorem swap {H X : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace X] (μ : Measure H) (ν : Measure X) [SFinite μ] [SFinite ν]
    {L : X → H} {b : X → ℂ} {u w : H → ℂ} {C : ℝ} (hL : Measurable L) (mb : Measurable b) (hb : Integrable b ν) (mu : Measurable u) (hu : ∀ y, ‖u y‖ ≤ C)
    (mw : Measurable w) (hw : Integrable w μ) (h1 : ∀ x, ∫⁻ y, ‖w (y * x)‖ₑ ∂μ = ∫⁻ y, ‖w y‖ₑ ∂μ)
    (h2 : ∀ x, ∫ y, u y * w (y * x) ∂μ = ∫ y, u (y * x⁻¹) * w y ∂μ) :
    ∫ y, (u y * ∫ x, b x * w (y * L x) ∂ν) ∂μ = ∫ y, (∫ x, b x * u (y * (L x)⁻¹) ∂ν) * w y ∂μ := by
  have i0 : Integrable (fun p : H × X => b p.2 * w (p.1 * L p.2)) (μ.prod ν) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm' _ (by fun_prop)]
    have e (x : X) : ∫⁻ y, ‖b x * w (y * L x)‖ₑ ∂μ = ‖b x‖ₑ * ∫⁻ y, ‖w y‖ₑ ∂μ := by
      simp only [enorm_mul]
      rw [lintegral_const_mul _ (by fun_prop), h1]
    simp only [e]
    rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_lt_top hb.2 hw.2
  have i1 : Integrable (fun p : H × X => u p.1 * (b p.2 * w (p.1 * L p.2))) (μ.prod ν) :=
    i0.bdd_mul (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => hu p.1)
  have i2 : Integrable (fun p : H × X => u (p.1 * (L p.2)⁻¹) * (w p.1 * b p.2)) (μ.prod ν) :=
    (hw.mul_prod hb).bdd_mul (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => hu _)
  calc _ = ∫ y, ∫ x, u y * (b x * w (y * L x)) ∂ν ∂μ := by simp only [integral_const_mul]
    _ = ∫ x, ∫ y, u y * (b x * w (y * L x)) ∂μ ∂ν := integral_integral_swap i1
    _ = ∫ x, ∫ y, u (y * (L x)⁻¹) * (w y * b x) ∂μ ∂ν := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [mul_comm (b x), ← mul_assoc, integral_mul_const, h2]
    _ = ∫ y, ∫ x, u (y * (L x)⁻¹) * (w y * b x) ∂ν ∂μ := (integral_integral_swap i2).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun x => by ring)

theorem cs {H : Type} [MeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ] {S : H → ℂ} {C : ℝ} (mS : Measurable S) (hS : ∀ y, ‖S y‖ ≤ C) :
    ∫⁻ y, ‖S y‖ₑ ∂μ ≤ ENNReal.ofReal (√(μ.real Set.univ) * √(∫ y, ‖S y‖ ^ 2 ∂μ)) := by
  have hp (p : ℝ≥0∞) : MemLp S p μ := .of_bound mS.aestronglyMeasurable C (.of_forall hS)
  rw [← ofReal_integral_norm_eq_lintegral_enorm (memLp_one_iff_integrable.1 (hp 1))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two (f := fun _ => 1) (g := fun y => ‖S y‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _) (memLp_const _) (hp _).norm
  simpa [Real.sqrt_eq_rpow] using this

theorem int_exp : Integrable fun t : ℝ => (Real.exp |t|)⁻¹ := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := 0), integrableOn_union]
  exact ⟨(integrableOn_exp_Iic 0).congr_fun (fun t ht => by rw [abs_of_nonpos ht, Real.exp_neg, inv_inv]) measurableSet_Iic,
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht => by rw [abs_of_pos ht, ← Real.exp_neg]) measurableSet_Ioi⟩

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem detPos_eq (g : G k n) : RamanujanBound.Change.detPos g = -lnd g := by
  rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl

theorem vol_eq [AdeleTopologyProperties k] {f : G k n → ℝ≥0∞} (mf : Measurable f) (hf : ∀ γ g, f (rat γ * g) = f g) :
    ∫⁻ g, f g ∂(RamanujanBound.Change.vol n k) = ∫⁻ g, f g ∂qm k n n := by
  obtain ⟨D, hD, e, h⟩ := (reduction_theory_quotient_measure k n n).2.2.2
  have hQ (γ : GL (Fin n) k) : IsUnipotentFromRow n γ := fun a _ ha => absurd a.2 (not_lt.2 ha)
  rw [e, ← lintegral_indicator hD]
  refine Eq.trans (lintegral_congr fun g => ?_) (RamanujanBound.Change.lintegral_unfold (mf.indicator hD))
  obtain ⟨γ, h1, h2⟩ := h g
  refine ((tsum_eq_single γ.1 fun δ hδ => ?_).trans ((Set.indicator_of_mem h1 f).trans (hf _ _))).symm
  exact Set.indicator_of_notMem (fun hd => hδ (congrArg Subtype.val (h2 ⟨δ, hQ δ⟩ hd))) f

end Pair
open Pair

theorem s_pair : St_pair := by
  intro k _ _ _ m ι
  obtain ⟨hfin, hs⟩ := slice_measure_integration k (m + 1) m.succ_pos
  have p0 : 0 ≤ ∫ t : ℝ, (Real.exp |t|)⁻¹ := integral_nonneg fun t => by positivity
  refine ⟨(∫ t : ℝ, (Real.exp |t|)⁻¹) * √((mu0 k (m + 1)).real Set.univ), by positivity, fun u w b hu hb hw => ?_⟩
  obtain ⟨C, hC⟩ := hu.bdd
  have mu : Measurable u := hu.cont.measurable
  have mw : Measurable w := hw.measurable
  have mb : Measurable b := hb.smooth.continuous.measurable
  have ib : Integrable b := hb.smooth.continuous.integrable_of_hasCompactSupport hb.compact
  have mL : Measurable (lift ι : _ → G k (m + 1)) := measurable_lift ι
  let μ : Measure (G k (m + 1)) := RamanujanBound.Change.vol (m + 1) k
  have : SFinite μ := Grand.Cusp.sFinite_vol
  have iw : Integrable w μ := (Grand.Cusp.integrable_detPos int_exp).mono' mw.aestronglyMeasurable (.of_forall hw.le)
  have hl (γ g) : u (RamanujanBound.Cusp.global γ * g) = u g := hu.inv γ g
  have e := swap μ volume mL mb ib mu hC mw iw (RamanujanBound.Change.lintegral_vol_mul (f := fun y => ‖w y‖ₑ) fun γ g => by rw [hw.left]) fun x => by
    have := RamanujanBound.Change.integral_vol_mul (φ := fun y => u (y * x⁻¹) * w y) (fun γ g => by rw [hw.left, mul_assoc, hl]) x
    simpa only [mul_inv_cancel_right] using this
  set S : G k (m + 1) → ℂ := smear ι b u with hS
  have mS : Measurable S :=
    (StronglyMeasurable.integral_prod_right (f := fun (y : G k (m + 1)) x => b x * u (y * (lift ι x)⁻¹)) (Measurable.stronglyMeasurable (by fun_prop))).measurable
  have bS (y) : ‖S y‖ ≤ ∫ x, ‖b x‖ * C :=
    norm_integral_le_of_norm_le (ib.norm.mul_const C) (.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have lS (γ g) : S (rat γ * g) = S g := integral_congr_ae (.of_forall fun x => congrArg (b x * ·) ((congrArg u (mul_assoc _ _ _)).trans (hl γ _)))
  have zS (z g) : ‖S (blockScalarDiagonal (m + 1) z * g)‖ₑ = ‖S g‖ₑ := by
    obtain ⟨c, hc⟩ := hu.cen z
    have h1 : ‖c‖ = 1 := MatrixCoefficientContinuity.norm_eq_one ⟨C, hC⟩ hu.ne hc
    have : S (blockScalarDiagonal (m + 1) z * g) = c * S g := by
      simp only [hS, True.ResonantSeries.smear, mul_assoc, hc, ← integral_const_mul, mul_left_comm]
    rw [this, enorm_mul, ← ofReal_norm c, h1, ENNReal.ofReal_one, one_mul]
  have ml : Measurable (lnd : G k (m + 1) → ℝ) := by
    have : (lnd : G k (m + 1) → ℝ) = fun g => -RamanujanBound.Change.detPos g := funext fun g => by rw [detPos_eq, neg_neg]
    rw [this]; exact RamanujanBound.Change.continuous_detPos.neg.measurable
  have mρ : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp |t|)⁻¹ := by fun_prop
  refine (congrArg norm e).trans_le ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).1 ?_)
  calc _ ≤ ∫⁻ y, ‖S y * w y‖ₑ ∂μ := by rw [ofReal_norm]; exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖S y‖ₑ * ENNReal.ofReal (Real.exp |lnd y|)⁻¹ ∂μ := lintegral_mono fun y => by
      rw [enorm_mul, ← ofReal_norm (w y), ← abs_neg, ← detPos_eq]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hw.le y)) _
    _ = _ := vol_eq (mS.enorm.mul (mρ.comp ml)) fun γ g => by
      rw [lS, ← abs_neg, ← detPos_eq, ← abs_neg (lnd g), ← detPos_eq, RamanujanBound.Change.detPos_mul, show RamanujanBound.Change.detPos (rat γ) = 0 from RamanujanBound.Change.detPos_global γ, zero_add]
    _ = _ := ((hs _ mS.enorm fun γ g _ => by rw [lS]).1 fun x g => zS _ g).1 _ mρ
    _ ≤ _ := by
      rw [mul_assoc, ENNReal.ofReal_mul p0, ofReal_integral_eq_lintegral_ofReal int_exp (.of_forall fun t => by positivity)]
      exact mul_le_mul_right (cs _ mS bS) _

end GeneralLinearForms.Link.A
