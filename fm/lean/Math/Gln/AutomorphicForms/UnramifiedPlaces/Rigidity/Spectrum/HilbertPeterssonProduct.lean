import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.HilbertBoundedKernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses
import Gln.GaussianModel.AllRanks.CuspForms.InvariantMeasure

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Steinberg (AdicGeneralLinear cv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.Arcs (Bump zInf intAt muAt)
open Grand.Jacquet (RealMat realMat)
open Grand.Edge (power)
open Grand.Cusp (unitsOff)
open RamanujanBound.Change.Series (rationals)
open RamanujanBound.Cusp (compArch)
open RamanujanBound.Cusp.Spectrum (archGL)

namespace PeterssonSpectrum
variable {n : ℕ}

theorem qs (γ : GL (Fin n) ℚ) : IsUnipotentFromRow n γ := fun a _ h _ => absurd a.isLt (not_lt.2 h)

theorem fund : ∃ D : Set (G ℚ n), qm ℚ n n = Measure.haar.restrict D ∧ IsFundamentalDomain (rationals n ℚ) D .haar := by
  have e : (Subgroup.closure {γ : GL (Fin n) ℚ | IsUnipotentFromRow n γ}).map rat = rationals n ℚ := by
    rw [Set.eq_univ_of_forall (s := {γ : GL (Fin n) ℚ | IsUnipotentFromRow n γ}) qs, Subgroup.closure_univ, ← MonoidHom.range_eq_map]; rfl
  have ex : ∃ D : Set (G ℚ n), MeasurableSet D ∧ ∀ g, ∃! γ : rationals n ℚ, γ.1 * g ∈ D :=
    ⟨_, RamanujanBound.Change.measurableSet_region, fun g =>
      (MonoidHom.ofInjective RamanujanBound.Change.global_injective).bijective.existsUnique_iff.2 (RamanujanBound.Change.existsUnique_region g)⟩
  refine ⟨ex.choose, ?_, .mk' ex.choose_spec.1.nullMeasurableSet ex.choose_spec.2⟩
  unfold qm
  rw [e]
  exact congrArg _ (dite_eq_left ex)

theorem lintegral_quotientMeasure_eq {F : G ℚ n → ℝ≥0∞} (h : IsInvariantRationalUnipotentFromRow n F) : ∫⁻ g, F g ∂qm ℚ n n = ∫⁻ g, F g ∂(RamanujanBound.Change.vol n ℚ) := by
  obtain ⟨D, e, d⟩ := fund (n := n)
  rw [e]
  exact d.setLIntegral_eq RamanujanBound.Change.isFundamentalDomain_region _ (by rintro ⟨_, γ, rfl⟩ g; exact h γ g (qs γ))

theorem integral_quotientMeasure_eq {F : Fn n} (h : IsInvariantRationalUnipotentFromRow n F) : ∫ g, F g ∂qm ℚ n n = ∫ g, F g ∂(RamanujanBound.Change.vol n ℚ) := by
  obtain ⟨D, e, d⟩ := fund (n := n)
  rw [e]
  exact d.setIntegral_eq RamanujanBound.Change.isFundamentalDomain_region (by rintro ⟨_, γ, rfl⟩ g; exact h γ g (qs γ))

theorem inv_right {α : Type} {F : G ℚ n → α} (h : IsInvariantRationalUnipotentFromRow n F) (y : G ℚ n) : IsInvariantRationalUnipotentFromRow n fun g => F (g * y) :=
  fun γ g e => by simp only [mul_assoc]; exact h γ _ e

theorem lint_right {F : G ℚ n → ℝ≥0∞} (h : IsInvariantRationalUnipotentFromRow n F) (y : G ℚ n) : ∫⁻ g, F (g * y) ∂qm ℚ n n = ∫⁻ g, F g ∂qm ℚ n n := by
  rw [lintegral_quotientMeasure_eq h, lintegral_quotientMeasure_eq (inv_right h y)]
  exact RamanujanBound.Change.lintegral_vol_mul (fun γ g => h γ g (qs γ)) y

theorem int_right {F : Fn n} (h : IsInvariantRationalUnipotentFromRow n F) (y : G ℚ n) : ∫ g, F (g * y) ∂qm ℚ n n = ∫ g, F g ∂qm ℚ n n := by
  rw [integral_quotientMeasure_eq h, integral_quotientMeasure_eq (inv_right h y)]
  exact RamanujanBound.Change.integral_vol_mul (fun γ g => h γ g (qs γ)) y

theorem detPos_eq (g : G ℚ n) : RamanujanBound.Change.detPos g = -lnd g := by
  rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
theorem logDet_eq_neg_detPos (g : G ℚ n) : lnd g = -RamanujanBound.Change.detPos g := by rw [detPos_eq, neg_neg]
theorem logDet_map_mul₂ (g h : G ℚ n) : lnd (g * h) = lnd g + lnd h := by simp only [logDet_eq_neg_detPos, RamanujanBound.Change.detPos_mul, neg_add]
theorem logDet_rational_mul (γ : GL (Fin n) ℚ) (g : G ℚ n) : lnd (rat γ * g) = lnd g := by
  have : lnd (rat γ : G ℚ n) = 0 := by rw [logDet_eq_neg_detPos, neg_eq_zero]; exact RamanujanBound.Change.detPos_global γ
  rw [logDet_map_mul₂, this, zero_add]
theorem logDet_continuous₂ : Continuous (lnd : G ℚ n → ℝ) := RamanujanBound.Change.continuous_detPos.neg.congr fun g => (logDet_eq_neg_detPos g).symm
theorem scalarMatrix_val₄ {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • 1 := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
theorem scalarMatrix_commute₄ {R : Type} [CommRing R] (z : Rˣ) (g : GL (Fin n) R) : Commute (blockScalarDiagonal n z) g := Units.ext (by simp [scalarMatrix_val₄])
theorem logDet_real_scalar (x : ℝ) : lnd (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = n * x := by
  have hl := GeneralLinearForms.Main.Top.adelic_analysis_logarithm_statement ℚ
  have e : GeneralLinearGroup.det (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = zr ℚ x ^ n := Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, scalarMatrix_val₄]; simp)
  have p (a : (Ad ℚ)ˣ) (j : ℕ) : ln (a ^ j) = j * ln a := by
    induction j with
    | zero => have := hl.mul 1 1; simp only [mul_one] at this; simp only [pow_zero, Nat.cast_zero, zero_mul]; linarith
    | succ j ih => rw [pow_succ, hl.mul, ih]; push_cast; ring
  rw [lnd, e, p, (hl.zr x).1]

theorem measurableSet_band₃ (a : ℝ) : MeasurableSet {g : G ℚ n | lnd g + a ∈ Set.Icc (0 : ℝ) 1} :=
  (logDet_continuous₂.add continuous_const).measurable measurableSet_Icc
theorem measurableSet_slab₇ : MeasurableSet {g : G ℚ n | lnd g ∈ Set.Icc (0 : ℝ) 1} := logDet_continuous₂.measurable measurableSet_Icc

theorem inv_ind {α : Type} [Zero α] {F : G ℚ n → α} (h : IsInvariantRationalUnipotentFromRow n F) : IsInvariantRationalUnipotentFromRow n ({g : G ℚ n | lnd g ∈ Set.Icc (0 : ℝ) 1}.indicator F) :=
  fun γ g e => ind_congr (by simp only [Set.mem_ofPred_eq, logDet_rational_mul]) (h γ g e)

theorem shift (hn : 1 ≤ n) {α : Type} [Zero α] {F : G ℚ n → α} (h : ∀ x g, F (blockScalarDiagonal n (zr ℚ x) * g) = F g) (a : ℝ) (y : G ℚ n) :
    ∃ y', {g : G ℚ n | lnd g + a ∈ Set.Icc (0 : ℝ) 1}.indicator (fun g => F (g * y)) =
      fun g => {g : G ℚ n | lnd g ∈ Set.Icc (0 : ℝ) 1}.indicator F (g * y') := by
  refine ⟨y * blockScalarDiagonal n (zr ℚ ((a - lnd y) / n)), funext fun g => ?_⟩
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : lnd (g * (y * blockScalarDiagonal n (zr ℚ ((a - lnd y) / n)))) = lnd g + a := by
    rw [logDet_map_mul₂, logDet_map_mul₂, logDet_real_scalar, mul_div_cancel₀ _ this]; ring
  have e' : F (g * (y * blockScalarDiagonal n (zr ℚ ((a - lnd y) / n)))) = F (g * y) := by
    rw [← mul_assoc, ← (scalarMatrix_commute₄ _ _).eq, h]
  exact ind_congr (by simp only [Set.mem_ofPred_eq, e]) e'.symm

theorem integral_band_eq_integral_slabMeasure (hn : 1 ≤ n) {f : Fn n} (h : Fa f) (a : ℝ) (y : G ℚ n) :
    ∫ g in {g : G ℚ n | lnd g + a ∈ Set.Icc (0 : ℝ) 1}, f (g * y) ∂qm ℚ n n = ∫ g, f g ∂slabMeasure n := by
  obtain ⟨y', e⟩ := shift hn h.flat a y
  rw [slabMeasure, ← integral_indicator (measurableSet_band₃ a), ← integral_indicator measurableSet_slab₇, e]
  exact int_right (inv_ind h.inv) y'

theorem lintegral_lnd_add_mem_Icc_eq_lintegral_slab (hn : 1 ≤ n) {F : G ℚ n → ℝ≥0∞} (h : IsInvariantRationalUnipotentFromRow n F) (h' : ∀ x g, F (blockScalarDiagonal n (zr ℚ x) * g) = F g) (a : ℝ) :
    ∫⁻ g in {g : G ℚ n | lnd g + a ∈ Set.Icc (0 : ℝ) 1}, F g ∂qm ℚ n n = ∫⁻ g, F g ∂slabMeasure n := by
  obtain ⟨y', e⟩ := shift hn h' a 1
  simp only [mul_one] at e
  rw [slabMeasure, ← lintegral_indicator (measurableSet_band₃ a), ← lintegral_indicator measurableSet_slab₇, e]
  exact lint_right (inv_ind h) y'

theorem right (hn : 1 ≤ n) {f : Fn n} (h : Fa f) (y : G ℚ n) : ∫ g, f (g * y) ∂slabMeasure n = ∫ g, f g ∂slabMeasure n := by
  have := integral_band_eq_integral_slabMeasure hn h 0 y
  simp only [add_zero] at this
  exact this

instance fin : IsFiniteMeasure (slabMeasure n) := ⟨by
  rw [slabMeasure, Measure.restrict_apply_univ, ← lintegral_indicator_one measurableSet_slab₇, lintegral_quotientMeasure_eq (inv_ind (F := 1) fun _ _ _ => rfl),
    lintegral_indicator_one measurableSet_slab₇]
  refine (measure_mono fun g hg => ?_).trans_lt (RamanujanBound.Change.vol_slab_lt_top 1)
  rw [RamanujanBound.Change.mem_boundedDeterminantSet_iff, detPos_eq, abs_neg, abs_of_nonneg hg.1]
  exact hg.2⟩

theorem mem {f : Fn n} (h : Bc f) : MemLp f 2 (slabMeasure n) :=
  let ⟨C, hC⟩ := h.bdd
  .of_bound h.cont.aestronglyMeasurable C (.of_forall hC)

theorem nrm_nonneg (f : Fn n) : 0 ≤ nrm f := Real.sqrt_nonneg _
theorem nrm_sq (f : Fn n) : nrm f ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂slabMeasure n := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
theorem petersson_self_eq_norm_sq (f : Fn n) : ip f f = ((nrm f ^ 2 : ℝ) : ℂ) := by rw [nrm_sq]; exact self_eq f
theorem petersson_conj_symm₂ (f f' : Fn n) : ip f f' = conj (ip f' f) := by
  rw [ip, ip, ← integral_conj]
  congr 1; funext g; simp [mul_comm]
theorem norm_petersson_le {f f' : Fn n} (h : Bc f) (h' : Bc f') : ‖ip f f'‖ ≤ nrm f * nrm f' := by
  rw [ip, nrm, nrm, cls_inner (mem h) (mem h'), cls_norm (mem h), cls_norm (mem h'), mul_comm]
  exact norm_inner_le_norm _ _

theorem boundedContinuous_right_translate {f : Fn n} (h : Bc f) (y : G ℚ n) : Bc fun g => f (g * y) :=
  ⟨h.cont.comp (continuous_mul_const y), h.bdd.imp fun _ e _ => e _⟩
theorem Fa_right_translate₂ {f : Fn n} (h : Fa f) (y : G ℚ n) : Fa fun g => f (g * y) :=
  ⟨⟨boundedContinuous_right_translate h.toBc y, inv_right h.inv y⟩, fun x g => by simp only [mul_assoc]; exact h.flat x _⟩
theorem boundedContinuous_smul_add (c : ℂ) {f f' : Fn n} (h : Bc f) (h' : Bc f') : Bc (c • f + f') := by
  obtain ⟨C, a⟩ := h.bdd
  obtain ⟨C', a'⟩ := h'.bdd
  refine ⟨(h.cont.const_smul c).add h'.cont, ‖c‖ * C + C', fun g => (norm_add_le _ _).trans (add_le_add ?_ (a' g))⟩
  exact (norm_smul_le c (f g)).trans (mul_le_mul_of_nonneg_left (a g) (norm_nonneg _))
theorem isFlatAutomorphic_smul_add (c : ℂ) {f f' : Fn n} (h : Fa f) (h' : Fa f') : Fa (c • f + f') :=
  ⟨⟨boundedContinuous_smul_add c h.toBc h'.toBc, fun γ g e => by simp only [Pi.add_apply, Pi.smul_apply, h.inv γ g e, h'.inv γ g e]⟩,
    fun x g => by simp only [Pi.add_apply, Pi.smul_apply, h.flat x g, h'.flat x g]⟩
theorem isFlatAutomorphic_mul_conj {f f' : Fn n} (h : Fa f) (h' : Fa f') : Fa fun g => f g * conj (f' g) := by
  obtain ⟨C, a⟩ := h.bdd
  obtain ⟨C', a'⟩ := h'.bdd
  refine ⟨⟨⟨h.cont.mul (continuous_conj.comp h'.cont), C * C', fun g => ?_⟩, fun γ g e => by simp only [h.inv γ g e, h'.inv γ g e]⟩,
    fun x g => by simp only [h.flat x g, h'.flat x g]⟩
  rw [norm_mul, norm_conj]
  exact mul_le_mul (a g) (a' g) (norm_nonneg _) ((norm_nonneg _).trans (a g))

theorem petersson_right_translate (hn : 1 ≤ n) {f f' : Fn n} (h : Fa f) (h' : Fa f') (y : G ℚ n) :
    ip (fun g => f (g * y⁻¹)) f' = ip f fun g => f' (g * y) := by
  have := right hn (isFlatAutomorphic_mul_conj (Fa_right_translate₂ h y⁻¹) h') y
  simp only [mul_inv_cancel_right] at this
  exact this.symm
theorem nrm_right (hn : 1 ≤ n) {f : Fn n} (h : Fa f) (y : G ℚ n) : nrm (fun g => f (g * y)) = nrm f := by
  have : ip (fun g => f (g * y)) (fun g => f (g * y)) = ip f f := right hn (isFlatAutomorphic_mul_conj h h) y
  rw [petersson_self_eq_norm_sq, petersson_self_eq_norm_sq, ofReal_inj] at this
  exact (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 this

theorem cpt (hn : 1 ≤ n) {Ω : Set (G ℚ n)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ f, Fa f → ∫ g in Ω, ‖f g‖ ^ 2 ∂Measure.haar ≤ C * nrm f ^ 2 := by
  obtain ⟨D, e, d⟩ := fund (n := n)
  obtain ⟨N, hN⟩ := cover (H := G ℚ n) (Γ := rationals n ℚ) Measure.haar (qm ℚ n n) Subtype.val lnd logDet_continuous₂
    (by rintro ⟨_, γ, rfl⟩ g; exact logDet_rational_mul γ g)
    (fun F hF => by
      rw [e]
      exact (d.lintegral_eq_tsum'' F).trans
        (lintegral_tsum fun γ : rationals n ℚ => (hF.comp (measurable_const_mul γ.1)).aemeasurable).symm)
    (by
      obtain ⟨U, o, u⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set (rationals n ℚ)))
      refine ⟨U, o.mem_nhds ((Set.ext_iff.1 u 1).2 rfl), fun γ γ' h => div_eq_one.1 ((Set.ext_iff.1 u (γ / γ')).1 h)⟩) hΩ
  refine ⟨N, fun f h => ?_⟩
  have c : Continuous fun g => ‖f g‖ ^ 2 := h.cont.norm.pow 2
  have i : Integrable (fun g => ‖f g‖ ^ 2) (slabMeasure n) := (memLp_two_iff_integrable_sq_norm h.cont.aestronglyMeasurable).1 (mem h.toBc)
  have p (μ : Measure (G ℚ n)) : 0 ≤ᵐ[μ] fun g => ‖f g‖ ^ 2 := Eventually.of_forall fun g => sq_nonneg ‖f g‖
  have := hN (fun g => ENNReal.ofReal (‖f g‖ ^ 2)) (ENNReal.ofReal (nrm f ^ 2)) c.measurable.ennreal_ofReal
    (by rintro ⟨_, γ, rfl⟩ g; exact congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) (h.inv γ g (qs γ))) fun a => by
      rw [nrm_sq, ofReal_integral_eq_lintegral_ofReal i (p _)]
      exact (lintegral_lnd_add_mem_Icc_eq_lintegral_slab hn (F := fun g => ENNReal.ofReal (‖f g‖ ^ 2)) (fun γ g q => by simp only [h.inv γ g q])
        (fun x g => by simp only [h.flat x g]) a).le
  rw [integral_eq_lintegral_of_nonneg_ae (p _) c.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rwa [ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_natCast]

theorem zero (hn : 1 ≤ n) {f : Fn n} (h : Fa f) (h0 : nrm f = 0) : f = 0 := by
  funext g
  obtain ⟨Ω, hΩ, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨C, hC⟩ := cpt hn hΩ
  have c : Continuous fun g => ‖f g‖ ^ 2 := h.cont.norm.pow 2
  have : ∫ g in Ω, ‖f g‖ ^ 2 ∂Measure.haar ≤ 0 := (hC f h).trans_eq (by rw [h0]; ring)
  have z := (integral_eq_zero_iff_of_nonneg (f := fun g => ‖f g‖ ^ 2) (μ := Measure.haar.restrict Ω) (fun g => sq_nonneg ‖f g‖)
    (c.continuousOn.integrableOn_compact hΩ)).1 (this.antisymm (integral_nonneg fun g => sq_nonneg ‖f g‖))
  have := Measure.eqOn_open_of_ae_eq (μ := .haar) (U := interior Ω) (f := fun g => ‖f g‖ ^ 2) (g := fun _ => 0)
    (ae_restrict_of_ae_restrict_of_subset interior_subset z) isOpen_interior c.continuousOn
    continuousOn_const (mem_interior_iff_mem_nhds.2 hg)
  simpa using this

instance firstCountable : FirstCountableTopology (G ℚ n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _

section
variable {X : Type} [MeasurableSpace X] {ν : Measure X} {κ : X → ℂ} {j : X → G ℚ n} (hκ : Integrable κ ν) (hj : Measurable j)
include hκ hj

theorem integrable_convolution_integrand₅ {f : Fn n} (h : Bc f) (g : G ℚ n) : Integrable (fun x => κ x * f (g * j x)) ν :=
  let ⟨_, hC⟩ := h.bdd
  int_mul hκ (h.cont.measurable.comp (hj.const_mul g)) fun _ _ => hC _

theorem boundedContinuous_convolution {f : Fn n} (h : Bc f) : Bc (cv ν κ j f) :=
  let ⟨C, hC⟩ := h.bdd
  ⟨int_cont hκ (fun g x => f (g * j x)) (fun _ => h.cont.comp (continuous_mul_const _))
    (fun g => h.cont.measurable.comp (hj.const_mul g)) fun _ _ => hC _, (∫ x, ‖κ x‖ ∂ν) * C,
    fun g => int_le hκ (F := fun x => f (g * j x)) fun _ _ => hC _⟩

theorem Au_convolution {f : Fn n} (h : Au f) : Au (cv ν κ j f) :=
  ⟨boundedContinuous_convolution hκ hj h.toBc, fun γ g e => by simp only [cv, mul_assoc, h.inv γ _ e]⟩

theorem Fa_convolution {f : Fn n} (h : Fa f) : Fa (cv ν κ j f) :=
  ⟨Au_convolution hκ hj h.toAu, fun x g => by simp only [cv, mul_assoc, h.flat x _]⟩

variable [SFinite ν]

theorem integral_convolution_swap {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {ω : Y → ℂ} (hω : Integrable ω μ) {l : Y → G ℚ n}
    (hl : Measurable l) {f : Fn n} (h : Bc f) :
    ∫ y, cv ν κ j f (l y) * ω y ∂μ = ∫ x, κ x * ∫ y, f (l y * j x) * ω y ∂μ ∂ν :=
  let ⟨_, hC⟩ := h.bdd
  swap hκ hω (fun x y => f (l y * j x)) (h.cont.measurable.comp ((hl.comp measurable_snd).mul (hj.comp measurable_fst))) fun _ _ => hC _

theorem petersson_convolution_left {f f' : Fn n} (h : Bc f) (h' : Bc f') : ip (cv ν κ j f) f' = ∫ x, κ x * ip (fun g => f (g * j x)) f' ∂ν :=
  let ⟨C, hC⟩ := h'.bdd
  integral_convolution_swap hκ hj (.of_bound (continuous_conj.comp h'.cont).aestronglyMeasurable C (.of_forall fun g => (norm_conj _).trans_le (hC g)))
    measurable_id h

theorem petersson_convolution_conj_right {f f' : Fn n} (h : Bc f) (h' : Bc f') :
    ip f (cv ν (fun x => conj (κ x)) j f') = ∫ x, κ x * ip f (fun g => f' (g * j x)) ∂ν := by
  rw [petersson_conj_symm₂, petersson_convolution_left (κ := fun x => conj (κ x)) (conjCLE.toContinuousLinearMap.integrable_comp hκ) hj h' h, ← integral_conj]
  congr 1; funext x
  rw [map_mul, conj_conj, ← petersson_conj_symm₂]

theorem avg_convolution {ι : Type} [Fintype ι] {l : (ι → Ad ℚ) → G ℚ n} (hl : Continuous l) {ω : (ι → Ad ℚ) → ℂ} (hω : Continuous ω)
    {f : Fn n} (h : Bc f) (g : G ℚ n) :
    avg (fun y => cv ν κ j f (l y * g) * ω y) = ∫ x, κ x * avg (fun y => f (l y * (g * j x)) * ω y) ∂ν := by
  have A := GeneralLinearForms.Main.Top.adelicAnalysis_average_holds ℚ ι
  have := A.prob
  simp only [← mul_assoc]
  exact integral_convolution_swap hκ hj (A.int ω hω) (hl.mul_const g).measurable h
end

theorem cont_uni {i : ℕ} : Continuous (uni : (Blk n i → Ad ℚ) → G ℚ n) := by
  have : Continuous (blk : (Blk n i → Ad ℚ) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
theorem cont_col {l : ℕ} : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad ℚ) → G ℚ n) :=
  cont_uni.comp (continuous_pi fun p => by split_ifs <;> fun_prop)
theorem continuous_conj_psi_mul_lst (c : ℚ) (p : ℕ) : Continuous fun x : Fin p → Ad ℚ => conj (psi (algebraMap ℚ _ c * lastEntry x)) := by
  refine continuous_conj.comp ((GeneralLinearForms.Main.Top.adelic_analysis_additive_character ℚ).2.2.1.comp (continuous_const.mul ?_))
  unfold lastEntry
  exact continuous_finsetSum _ fun a _ => by split_ifs <;> fun_prop

theorem isBoundedContinuous_step (c : ℚ) (p : ℕ) {f : Fn n} (h : Bc f) : Bc (step c p f) := by
  have A := GeneralLinearForms.Main.Top.adelicAnalysis_average_holds ℚ (Fin p)
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨A.cont (G ℚ n) (fun g x => f (RankinSelbergDefinitions.col p x * g) * conj (psi (algebraMap ℚ _ c * lastEntry x)))
    ((h.cont.comp ((cont_col.comp continuous_snd).mul continuous_fst)).mul ((continuous_conj_psi_mul_lst c p).comp continuous_snd)), C, fun g => A.le _ _ fun x => ?_⟩
  rw [norm_mul, norm_conj, (GeneralLinearForms.Main.Top.adelic_analysis_additive_character ℚ).2.1, mul_one]
  exact hC _

theorem isBoundedContinuous_fourierCoeff (c : ℚ) {f : Fn n} (h : Bc f) : ∀ i, Bc (coF c f i)
  | 0 => h
  | i + 1 => isBoundedContinuous_step c _ (isBoundedContinuous_fourierCoeff c h i)

theorem op (hn : 1 ≤ n) (Ω : Set (G ℚ n)) (L : ℝ) (T : Fn n → Fn n) (hT : IsOp Ω L T) : OperatorProperties Ω L T := by
  obtain ⟨X, _, ν, κ, j, _, hκ, hj, hΩ, hL, rfl⟩ := hT
  have L0 : 0 ≤ ∫ x, ‖κ x‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
  refine ⟨fun f => ⟨boundedContinuous_convolution hκ hj, Au_convolution hκ hj, Fa_convolution hκ hj, fun h c => ⟨(Au_convolution hκ hj ⟨h, c.1⟩).inv, fun i a b g => ?_⟩⟩,
    fun c f f' h h' => funext fun g => ?_, fun ι s c f h => funext fun g => ?_, fun f g A a h => ?_, fun f h => ?_, fun f h => ?_,
    fun y c f g => ?_, ?_⟩
  · have := avg_convolution hκ hj (cont_uni (i := i)) (continuous_const (y := (1 : ℂ))) h g
    simpa only [mul_one, c.2 i a b, mul_zero, integral_zero] using this
  · simp only [cv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul, ← integral_add ((integrable_convolution_integrand₅ hκ hj h g).const_mul c) (integrable_convolution_integrand₅ hκ hj h' g)]
    congr 1; funext x; ring
  · simp only [cv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    rw [← integral_finsetSum s fun i hi => (integrable_convolution_integrand₅ hκ hj (h i hi) g).const_mul (c i)]
    congr 1; funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact (int_le hκ fun x hx => h _ (hΩ x hx)).trans (mul_le_mul_of_nonneg_right hL a)
  · have b := boundedContinuous_convolution hκ hj h.toBc
    have e := petersson_convolution_left hκ hj h.toBc b
    have : ‖ip (cv ν κ j f) (cv ν κ j f)‖ ≤ (∫ x, ‖κ x‖ ∂ν) * (nrm f * nrm (cv ν κ j f)) := by
      rw [e]
      exact int_le hκ fun x _ => (norm_petersson_le (boundedContinuous_right_translate h.toBc _) b).trans_eq (by rw [nrm_right hn h])
    rw [petersson_self_eq_norm_sq, norm_real, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc, sq] at this
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (nrm_nonneg f))
    rcases (nrm_nonneg (cv ν κ j f)).eq_or_lt with z | z
    · exact z.symm.trans_le (mul_nonneg L0 (nrm_nonneg f))
    · exact le_of_mul_le_mul_right this z
  · have : ∀ i, coF 1 (cv ν κ j f) i = cv ν κ j (coF 1 f i) := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        funext g
        rw [coF, ih]
        exact avg_convolution hκ hj cont_col (continuous_conj_psi_mul_lst 1 _) (isBoundedContinuous_fourierCoeff 1 h i) g
    exact this (n - 1 - 0)
  · simp only [cv]
    congr 1; funext x
    by_cases e : κ x = 0
    · simp [e]
    · rw [mul_assoc g, mul_assoc g, (c _ (hΩ x e)).eq]
  · rintro Ω' L' _ ⟨Y, _, μ, ω, l, _, hω, hl, hΩ', -, rfl⟩ c f h
    funext g
    have := integral_convolution_swap hκ hj hω (hl.const_mul g) h
    simp only [mul_comm _ (ω _)] at this
    refine Eq.trans ?_ this.symm
    simp only [cv]
    congr 1; funext x
    by_cases e : κ x = 0
    · simp [e]
    congr 2; funext y
    by_cases e' : ω y = 0
    · simp [e']
    · rw [mul_assoc g, mul_assoc g, (c _ (hΩ x e) _ (hΩ' y e')).eq]

variable (n) in
abbrev muInf : Measure (G ℚ n) := Measure.haar.restrict ((unitsOff n ∅ : Subgroup (G ℚ n)) : Set (G ℚ n))
def jInf : G ℚ n →* G ℚ n := archGL.comp compArch
theorem jInf_cont : Continuous (jInf (n := n)) := RamanujanBound.Cusp.Spectrum.continuous_archGL.comp RamanujanBound.Cusp.continuous_compArch
theorem jInf_at (x : G ℚ n) : IsTrivialOff ∅ (jInf x) := fun v _ => RamanujanBound.Cusp.Spectrum.comp_archGL (v := v) (compArch x)
theorem realMatrix_eq_ent_compArch (x : G ℚ n) : rm x = ent (compArch x).val := rfl
theorem rm_jInf_eq_rm (x : G ℚ n) : rm (jInf x) = rm x :=
  congrArg (fun y : GL (Fin n) (EE ℚ) => ent y.val) (RamanujanBound.Cusp.Spectrum.compArch_archGL (compArch x))
theorem realMatrix_one : rm (1 : G ℚ n) = ent 1 := congrArg (fun y : GL (Fin n) (EE ℚ) => ent y.val) (compArch (n := n) (E := ℚ)).map_one
theorem zInf_eq (β : BumpFunctionData n) (s : ℂ) : zInf β s = cv (muInf n) (fun x => β (rm x) * power (s + (n - 1) / 2) x) jInf := rfl
theorem smoothing_eq_convolution₃ (β : BumpFunctionData n) : sm β = cv (muInf n) (fun x => β (rm x)) jInf := by
  have : ((1 : ℂ) - n) / 2 + (n - 1) / 2 = 0 := by ring
  funext f
  rw [sm, zInf_eq, this]
  simp only [power, neg_zero, zero_mul, Complex.exp_zero, mul_one]
theorem int_inf {β : BumpFunctionData n} (h : Bump β) (s : ℂ) : Integrable (fun x => β (rm x) * power s x) (muInf n) :=
  Arcs.CuspClassStability.integrable_inf h s
theorem integrable_bump_realMatrix {β : BumpFunctionData n} (h : Bump β) : Integrable (fun x => β (rm x)) (muInf n) := by
  simpa only [power, neg_zero, zero_mul, Complex.exp_zero, mul_one] using int_inf h 0

theorem opInf (β : BumpFunctionData n) (h : Bump β) (x : ℝ) : ∃ L, ∀ (β' : BumpFunctionData n) (s : ℂ), Bump β' → (∀ y, ‖β' y‖ ≤ ‖β y‖) → |s.re| ≤ x →
    IsOp {g | IsTrivialOff ∅ g ∧ rm g ∈ tsupport β} L (zInf β' s) := by
  refine ⟨∫ g, ‖β (rm g) * power (x + (n - 1) / 2) g‖ + ‖β (rm g) * power (-x + (n - 1) / 2) g‖ ∂muInf n, fun β' s h' b hs =>
    ⟨_, _, muInf n, _, jInf, inferInstance, int_inf h' _, jInf_cont.measurable, fun g hg => ⟨jInf_at g, ?_⟩, ?_, zInf_eq β' s⟩⟩
  · rw [rm_jInf_eq_rm]
    exact subset_tsupport _ (norm_pos_iff.1 ((norm_pos_iff.2 (left_ne_zero_of_mul hg)).trans_le (b _)))
  · refine integral_mono (int_inf h' _).norm ((int_inf h _).norm.add (int_inf h _).norm) fun g => ?_
    simp only [norm_mul, Grand.Edge.norm_power, ← mul_add, add_re, neg_re, ofReal_re]
    refine mul_le_mul (b _) ?_ (Real.exp_nonneg _) (norm_nonneg _)
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    rcases le_total 0 (RamanujanBound.Change.detPos g) with d | d
    · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) d))
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (by linarith) d)) (Real.exp_nonneg _)

theorem jFin_cont (v : Pl ℚ) : Continuous (finitePlaceEmbedding v : AdicGeneralLinear v n → G ℚ n) := RamanujanBound.Cusp.continuous_matrixAt
theorem convolutionAt_eq (v : Pl ℚ) (κ : AdicGeneralLinear v n → ℂ) : convolutionAt v κ = cv (muAt n v) κ (finitePlaceEmbedding v) :=
  funext fun _ => funext fun _ => Arcs.LocalHaarMeasure.int _

theorem opAct (μ : G ℚ n →₀ ℂ) : IsOp (μ.support : Set (G ℚ n)) (mass μ) (act μ) := by
  let : MeasurableSpace μ.support := ⊤
  refine ⟨μ.support, ⊤, Measure.count, fun x => μ x.1, Subtype.val, inferInstance, .of_finite, measurable_from_top, fun x _ => x.2, ?_, ?_⟩
  · rw [integral_count]
    exact (Finset.sum_coe_sort μ.support fun x => ‖μ x‖).le
  · funext f g
    rw [cv, integral_count]
    exact (Finset.sum_coe_sort μ.support fun x => μ x * f (g * x)).symm

theorem adj (hn : 1 ≤ n) {X : Type} [Group X] [MeasurableSpace X] [MeasurableInv X] {ν : Measure X} [SFinite ν] [ν.IsInvInvariant] {κ : X → ℂ}
    (hκ : Integrable κ ν) (j : X →* G ℚ n) (hj : Measurable j) {f f' : Fn n} (h : Fa f) (h' : Fa f') :
    ip (cv ν κ j f) f' = ip f (cv ν (fun x => conj (κ x⁻¹)) j f') := by
  rw [petersson_convolution_left hκ hj h.toBc h'.toBc, petersson_convolution_conj_right (κ := fun x => κ x⁻¹) hκ.comp_inv hj h.toBc h'.toBc, ← integral_inv_eq_self]
  simp only [map_inv, petersson_right_translate hn h h']

instance : (muInf n).IsInvInvariant := ⟨by
  have := ((Measure.measurePreserving_inv (Measure.haar : Measure (G ℚ n))).restrict_preimage
    (Grand.Cusp.isOpen_unitsOff (n := n) (E := ℚ) (S := ∅)).measurableSet).map_eq
  rw [show (Inv.inv ⁻¹' ((unitsOff n ∅ : Subgroup (G ℚ n)) : Set (G ℚ n))) = (unitsOff n ∅ : Subgroup (G ℚ n)) from
    Set.ext fun _ => (unitsOff n ∅ : Subgroup (G ℚ n)).inv_mem_iff] at this
  exact this⟩

theorem adjInf (hn : 1 ≤ n) (β : BumpFunctionData n) (h : Bump β) : ∃ β' : BumpFunctionData n, Bump β' ∧ (∀ g, β' (rm g) = conj (β (rm g⁻¹))) ∧
    ∀ f f', Fa f → Fa f' → ip (sm β f) f' = ip f (sm β' f') := by
  obtain ⟨β', b, e⟩ := adjoint β h.1 h.2.1 h.2.2
  have e' (g : G ℚ n) : β' (rm g) = conj (β (rm g⁻¹)) := by rw [realMatrix_eq_ent_compArch, realMatrix_eq_ent_compArch, map_inv]; exact e _
  refine ⟨β', b, e', fun f f' a a' => ?_⟩
  simp only [smoothing_eq_convolution₃, e']
  exact adj hn (integrable_bump_realMatrix h) jInf jInf_cont.measurable a a'

theorem exists_approximate_identity : ∃ β : ℕ → BumpFunctionData n, (∀ i, Bump (β i)) ∧ (∀ ε > 0, ∀ᶠ i in atTop, Narrow ε (β i)) ∧ (∀ i, IsOp {g | IsTrivialOff ∅ g} 1 (sm (β i))) ∧
    ∀ f : Fn n, Continuous f → ∀ g, Tendsto (fun i => sm (β i) f g) atTop (𝓝 (f g)) := by
  obtain ⟨b, hb, hε⟩ := bumps (A := mixedEmbedding.mixedSpace ℚ) (n := n)
  have ts (i) (c : ℝ) : tsupport (fun x => ((c * b i x : ℝ) : ℂ)) ⊆ tsupport (b i) :=
    closure_mono fun x hx e => hx (by simp [e])
  have bu (i) (c : ℝ) : Bump (fun x : RealMat n n ℚ => ((c * b i x : ℝ) : ℂ)) :=
    ⟨ofRealCLM.contDiff.comp (contDiff_const.mul (hb i).1), (hb i).2.1.isCompact.of_isClosed_subset isClosed_closure (ts i c),
      fun x hx => (hb i).2.2.1 x (ts i c hx)⟩
  have pos (i) : 0 < ∫ x, b i (rm x) ∂muInf n := by
    have : Integrable (fun x => b i (rm x)) (muInf n) := by simpa using (integrable_bump_realMatrix (bu i 1)).re
    refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hb i).2.2.2.1 (rm x)) this).2 ?_
    refine (IsOpen.inter ((hb i).1.continuous.comp Arcs.CuspClassStability.continuous_realMat).isOpen_support Grand.Cusp.isOpen_unitsOff).measure_pos _
      ⟨1, ?_, one_mem _⟩
    show b i (rm 1) ≠ 0
    rw [realMatrix_one, (hb i).2.2.2.2]; exact one_ne_zero
  let β (i : ℕ) : BumpFunctionData n := fun x => (((∫ x, b i (rm x) ∂muInf n)⁻¹ * b i x : ℝ) : ℂ)
  have one (i) : ∫ x, (∫ x, b i (rm x) ∂muInf n)⁻¹ * b i (rm x) ∂muInf n = 1 := by
    rw [integral_const_mul, inv_mul_cancel₀ (pos i).ne']
  have h1 (i) : ∫ x, β i (rm x) ∂muInf n = 1 := by
    simp only [β]; rw [integral_complex_ofReal, one, ofReal_one]
  have h2 (i) : ∫ x, ‖β i (rm x)‖ ∂muInf n ≤ 1 := by
    refine le_of_eq (Eq.trans ?_ (one i))
    congr 1; funext x
    exact (norm_real _).trans (Real.norm_of_nonneg (mul_nonneg (inv_pos.2 (pos i)).le ((hb i).2.2.2.1 _)))
  refine ⟨β, fun i => bu i _, fun ε e => (hε ε e).mono fun i h => ⟨bu i _, fun x hx => ?_⟩,
    fun i => ⟨_, _, muInf n, _, jInf, inferInstance, integrable_bump_realMatrix (bu i _), jInf_cont.measurable, fun x _ => jInf_at x, h2 i, smoothing_eq_convolution₃ _⟩,
    fun f c g => ?_⟩
  · rw [realMatrix_one]; exact h x (ts i _ hx)
  · simp only [smoothing_eq_convolution₃]
    refine approx (fun i => integrable_bump_realMatrix (bu i _)) h1 h2 (c.comp (jInf_cont.const_mul g)).measurable fun ε e => ?_
    have k : Continuous fun y : GL (Fin n) (mixedEmbedding.mixedSpace ℚ) => f (g * archGL y) :=
      c.comp (RamanujanBound.Cusp.Spectrum.continuous_archGL.const_mul g)
    obtain ⟨δ, d, hδ⟩ := near (k.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ e))
    filter_upwards [hε δ d] with i hi x hx
    have : f (g * archGL (compArch x)) ∈ Metric.closedBall (f (g * archGL 1)) ε :=
      hδ (compArch x) (hi (rm x) (ts i _ (subset_tsupport (β i) hx)))
    rw [MonoidHom.map_one, mul_one] at this
    exact mem_closedBall_iff_norm.1 this

end PeterssonSpectrum
open PeterssonSpectrum

theorem peterssonConvolutionStatement_holds : HilbertPeterssonConvolutionStatement := fun n hn =>
  { fin := PeterssonSpectrum.fin
    zero := fun _ => PeterssonSpectrum.zero hn
    right := fun _ => PeterssonSpectrum.right hn
    integralDeterminantBandEq := fun f h t => by
      have := integral_band_eq_integral_slabMeasure hn h (t + 1) 1
      simp only [mul_one] at this
      have e : determinantBand n t = {g : G ℚ n | lnd g + (t + 1) ∈ Set.Icc (0 : ℝ) 1} := by
        ext g
        simp only [determinantBand, Set.mem_ofPred_eq, Set.mem_Icc]
        constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
      rw [e]
      exact this
    emb := ⟨cls (slabMeasure n), fun c _ _ h h' => ⟨isFlatAutomorphic_smul_add c h h', cls_lin c (mem h.toBc) (mem h'.toBc), cls_inner (mem h.toBc) (mem h'.toBc),
      cls_norm (mem h.toBc)⟩⟩
    cpt := fun _ => PeterssonSpectrum.cpt hn
    op := PeterssonSpectrum.op hn
    opInf := PeterssonSpectrum.opInf
    opAt := fun v κ h => by
      have := ((Arcs.s_haar (E := ℚ)).haar n v).2.2.2
      exact ⟨_, _, muAt n v, κ, finitePlaceEmbedding v, inferInstance, h, (jFin_cont v).measurable, fun x hx => ⟨x, hx, rfl⟩, le_rfl, convolutionAt_eq v κ⟩
    opAct := PeterssonSpectrum.opAct
    adjInf := PeterssonSpectrum.adjInf hn
    adjAt := fun v κ f f' h a a' => by
      have := ((Arcs.s_haar (E := ℚ)).haar n v).2.2.2
      rw [convolutionAt_eq, convolutionAt_eq]
      exact adj hn (h.1.continuous.integrable_of_hasCompactSupport h.2) (finitePlaceEmbedding v) (jFin_cont v).measurable a a'
    existsApproximateIdentity := PeterssonSpectrum.exists_approximate_identity }

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
