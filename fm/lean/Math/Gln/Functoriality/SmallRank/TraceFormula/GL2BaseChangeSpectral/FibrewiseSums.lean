import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CentralIntegration
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.BadPairsStatement
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.MellinInversion
section
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.FibreRegrouping
def prodFiberEquiv {A B P Q : Type} (p : A → P) (q : B → Q) (c : P × Q) :
    ((fun x : A × B => (p x.1, q x.2)) ⁻¹' {c}) ≃ {i // p i = c.1} × {j // q j = c.2} where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩
  left_inv x := rfl
  right_inv y := rfl
theorem fib_sum {A B P Q : Type} (p : A → P) (q : B → Q) {L : A × B → ℂ} {s : ℂ} (h : HasSum L s) :
    HasSum (fun c : P × Q => ∑' x : {i // p i = c.1} × {j // q j = c.2}, L (x.1.1, x.2.1)) s := by
  have e := h.tsum_fiberwise (fun x : A × B => (p x.1, q x.2))
  have f : (fun c : P × Q => ∑' x : {i // p i = c.1} × {j // q j = c.2}, L (x.1.1, x.2.1)) =
      fun c => ∑' b : (fun x : A × B => (p x.1, q x.2)) ⁻¹' {c}, L b :=
    funext fun c => ((prodFiberEquiv p q c).tsum_eq fun x : {i // p i = c.1} × {j // q j = c.2} => L (x.1.1, x.2.1)).symm
  rw [f]; exact e
theorem regroup {I P Q : Type} [Fintype I] {ι₁ ι₂ : I → Type} (p : ∀ a, ι₁ a → P) (q : ∀ a, ι₂ a → Q)
    (L L' : ∀ a, ι₁ a × ι₂ a → ℂ) (A A' : I → ℂ) (h : ∀ a, HasSum (L a) (A a)) (h' : ∀ a, HasSum (L' a) (A' a))
    (e : ∀ σ τ, ∑ a, ∑' x : {i // p a i = σ} × {j // q a j = τ}, L a (x.1.1, x.2.1) =
      ∑ a, ∑' x : {i // p a i = σ} × {j // q a j = τ}, L' a (x.1.1, x.2.1)) : ∑ a, A a = ∑ a, A' a := by
  have s := hasSum_sum (s := Finset.univ) fun a _ => fib_sum (p a) (q a) (h a)
  have s' := hasSum_sum (s := Finset.univ) fun a _ => fib_sum (p a) (q a) (h' a)
  have f : (fun c : P × Q => ∑ a, ∑' x : {i // p a i = c.1} × {j // q a j = c.2}, L a (x.1.1, x.2.1)) =
      fun c => ∑ a, ∑' x : {i // p a i = c.1} × {j // q a j = c.2}, L' a (x.1.1, x.2.1) := funext fun c => e c.1 c.2
  rw [f] at s
  exact s.unique s'
theorem iter_sum {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (m' : Measure Y) [SFinite m]
    [SFinite m'] [Fintype I] (f : I → X → Y → ℂ) (hf : ∀ a, Integrable (fun p : X × Y => f a p.1 p.2) (m.prod m')) :
    ∫ x, ∫ y, ∑ a, f a x y ∂m' ∂m = ∑ a, ∫ x, ∫ y, f a x y ∂m' ∂m := by
  have hi : Integrable (fun p : X × Y => ∑ a, f a p.1 p.2) (m.prod m') := integrable_finsetSum _ fun a _ => hf a
  refine (integral_prod _ hi).symm.trans ?_
  rw [integral_finsetSum _ fun a _ => hf a]
  exact Finset.sum_congr rfl fun a _ => integral_prod _ (hf a)
end CyclicBaseChange.E.S.FibreRegrouping
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace TermwiseIntegrationLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap)
section hs
variable {α ι : Type*} [MeasurableSpace α] {ν : Measure α} [Countable ι]
theorem hs_int {F : ι → α → ℂ} {g : α → ℂ} (hF : ∀ i, Integrable (F i) ν)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂ν) (hg : ∀ a, HasSum (fun i => F i a) (g a)) :
    Integrable g ν ∧ HasSum (fun i => ∫ a, F i a ∂ν) (∫ a, g a ∂ν) := by
  have h2 := hasSum_integral_of_summable_integral_norm hF hs
  have e : (fun a => ∑' i, F i a) = g := funext fun a => (hg a).tsum_eq
  rw [e] at h2
  refine ⟨⟨?_, ?_⟩, h2⟩
  · exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι)) (f := fun s a => ∑ i ∈ s, F i a)
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => (hF i).1) (.of_forall hg)
  · have b : ∀ a, ‖g a‖ₑ ≤ ∑' i, ‖F i a‖ₑ := fun a => by
      have t : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, F i a‖ₑ) atTop (𝓝 ‖g a‖ₑ) :=
        (continuous_enorm.tendsto _).comp (hg a)
      refine le_of_tendsto' t fun s => (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum s)
    have c : ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂ν ≠ ⊤ := by
      have : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂ν = ENNReal.ofReal (∫ a, ‖F i a‖ ∂ν) := fun i =>
        (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
      simp only [this]
      exact hs.tsum_ofReal_ne_top
    refine lt_of_le_of_lt (lintegral_mono b) ?_
    rw [lintegral_tsum fun i => (hF i).1.enorm]
    exact lt_top_iff_ne_top.2 c
end hs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section wk
variable {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ}
theorem hasSum_whittakerCoeff {ι : Type} [Countable ι] (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {h : ι → G K n → ℂ} {f : G K n → ℂ} {c : ι → ℝ}
    (hc : ∀ i, Continuous (h i)) (hb : ∀ i x, ‖h i x‖ ≤ c i) (hs : Summable c)
    (hf : ∀ x, HasSum (fun i => h i x) (f x)) (g : G K n) :
    HasSum (fun i => PartialWhittakerCoefficient χ 1 (h i) g) (PartialWhittakerCoefficient χ 1 f g) := by
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) 1).prob
  have nb : ∀ (i) (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1), ‖h i (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))‖ ≤ c i := fun i u => by
    rw [norm_mul, RCLike.norm_conj, hχ.nrm, mul_one]; exact hb i _
  have hi : ∀ i, Integrable (fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1 => h i (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)))
      ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1)) := fun i =>
    Integrable.of_bound (RankinSelbergTheory.A1.continuous_whittakerIntegrand₂ hχ (hc i) 1 g).aestronglyMeasurable (c i) (.of_forall (nb i))
  refine (hs_int (F := fun i (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1) => h i (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)))
    (g := fun u => f (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) hi ?_ fun u => (hf _).mul_right _).2
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_) hs
  have := integral_mono (hi i).norm (integrable_const (c i)) (fun u => nb i u)
  simpa using this
theorem whittakerCoeff_const_mul (c : ℂ) (f : G K n → ℂ) (g : G K n) : PartialWhittakerCoefficient χ 1 (fun x => c * f x) g = c * PartialWhittakerCoefficient χ 1 f g := by
  simp only [PartialWhittakerCoefficient, mul_assoc, integral_const_mul]
theorem whittakerCoeff_mul_const (c : ℂ) (f : G K n → ℂ) (g : G K n) : PartialWhittakerCoefficient χ 1 (fun x => f x * c) g = PartialWhittakerCoefficient χ 1 f g * c := by
  simp only [PartialWhittakerCoefficient, mul_comm _ c, mul_assoc, integral_const_mul]
theorem norm_whittakerCoeff_le (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {f : G K n → ℂ} {B : ℝ} (h : ∀ x, ‖f x‖ ≤ B) (g : G K n) : ‖PartialWhittakerCoefficient χ 1 f g‖ ≤ B :=
  RankinSelbergTheory.C2.norm_partialWhittakerCoefficient_le hχ fun u => h _
end wk
theorem st_apply (ψ : G K n → ℂ) (y : G K n) : st ψ y = conj (ψ (iT y)) := rfl
theorem seminormBound_star {φ : G K n → ℂ} {k B} (h : RightDerivativesBounded₂ k B φ) : RightDerivativesBounded₂ k B (star φ) := fun i hi g => by
  rw [RankinSelbergTheory.L2.lc_star, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]; exact h i hi g
theorem sc_st {ψ : G K n → ℂ} (h : IsSmoothBoundedCuspidal ψ) : IsSmoothBoundedCuspidal (st ψ) := RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose (RankinSelbergTheory.L2.sc_star h)
theorem fix_star {U} {ψ : G K n → ℂ} (h : Fix U ψ) : Fix U (star ψ) := fun u hu g => by
  simp only [Pi.star_apply, h u hu]
theorem fix_mono {U V : Subgroup (GF K n)} {ψ : G K n → ℂ} (h : Fix U ψ) (e : V ≤ U) : Fix V ψ := fun u hu g => h u (e hu) g
theorem kap_neg {κ : ℝ → ℂ} (h : Kap κ) : Kap fun x => κ (-x) :=
  ⟨h.1.comp contDiff_neg, h.2.comp_homeomorph (Homeomorph.neg ℝ)⟩
theorem ad_cont : Continuous (ad : G K n → ℝ) := continuous_ideleNorm₃.comp (AutomorphicRepresentationsGL.continuous_adelicDet)
theorem wt_cont (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ) :
    Continuous fun p : G K n × G K n => wt C κ p.1 p.2 := by
  have c1 : Continuous fun z : G K n => (C.χ₁ (adelicDet z) : ℂ) :=
    Units.continuous_val.comp (C.c₁.comp AutomorphicRepresentationsGL.continuous_adelicDet)
  have c2 : Continuous fun z : G K n => (C.χ₂ (adelicDet z) : ℂ) :=
    Units.continuous_val.comp (C.c₂.comp AutomorphicRepresentationsGL.continuous_adelicDet)
  have a : Continuous (ad : G K n → ℝ) := ad_cont
  have s : Continuous fun z : G K n => ((√(ad z) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp a)
  have l : Continuous fun p : G K n × G K n => κ (-Real.log (ad p.1 * ad p.2)) := by
    refine hκ.1.continuous.comp (Continuous.neg (Continuous.log ((a.comp continuous_fst).mul (a.comp continuous_snd)) fun p => ?_))
    exact (mul_pos (RankinSelbergTheory.ad_pos _) (RankinSelbergTheory.ad_pos _)).ne'
  exact (((c1.comp continuous_fst).mul (s.comp continuous_fst)).mul
    ((c2.comp continuous_snd).mul (s.comp continuous_snd))).mul l
theorem wt_bd (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ) (σ : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z y : G K n, ‖wt C κ z y‖ ≤ c * (ad z ^ σ * ad y ^ σ) := by
  obtain ⟨M, hM⟩ := hκ.1.continuous.bounded_above_of_compact_support hκ.2
  obtain ⟨R, hR⟩ := hκ.2.isCompact.isBounded.subset_closedBall 0
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * Real.exp (|R| / 2 + |σ| * |R|), by positivity, fun z y => ?_⟩
  have pz := RankinSelbergTheory.ad_pos z
  have py := RankinSelbergTheory.ad_pos y
  set t := ad z * ad y with ht
  have t0 : 0 < t := mul_pos pz py
  have e1 : ‖wt C κ z y‖ = √t * ‖κ (-Real.log t)‖ := by
    simp only [wt, norm_mul, C.u₁, C.u₂, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [ht, Real.sqrt_mul pz.le]
  have e2 : ad z ^ σ * ad y ^ σ = Real.exp (σ * Real.log t) := by
    rw [← Real.mul_rpow pz.le py.le, ← ht, Real.rpow_def_of_pos t0, mul_comm]
  rw [e1, e2]
  by_cases h0 : κ (-Real.log t) = 0
  · rw [h0, norm_zero, mul_zero]; positivity
  have m : -Real.log t ∈ tsupport κ := subset_tsupport _ h0
  have l : |Real.log t| ≤ |R| := by
    have := hR m
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg] at this
    exact this.trans (le_abs_self _)
  have e3 : √t = Real.exp (Real.log t / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos t0]; ring_nf
  rw [e3, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  have : Real.exp (Real.log t / 2) ≤ Real.exp (|R| / 2 + |σ| * |R| + σ * Real.log t) := by
    apply Real.exp_le_exp.2
    have a1 := le_abs_self (Real.log t)
    have a2 : -(|σ| * |R|) ≤ σ * Real.log t := by
      have : |σ * Real.log t| ≤ |σ| * |R| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left l (abs_nonneg _)
      linarith [neg_abs_le (σ * Real.log t)]
    linarith
  calc ‖κ (-Real.log t)‖ * Real.exp (Real.log t / 2) ≤ M * Real.exp (|R| / 2 + |σ| * |R| + σ * Real.log t) :=
        mul_le_mul (hM _) this (Real.exp_pos _).le M0
    _ = _ := rfl
end TermwiseIntegrationLemmas
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace TermwiseIntegrationLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_rapidDecay_lastRow {Φ : AdelicRowVector K (Fin n) → ℂ} (h : Rap Φ) : Continuous fun z : G K n => Φ (lr z) := h.1.comp RankinSelbergTheory.C2.lr_cont
theorem continuous_whittakerCoeff_true {φ : G K n → ℂ} (h : Continuous φ) : Continuous (PartialWhittakerCoefficient (χb K true) 1 φ) := RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient (RankinSelbergTheory.L2.ps_χb true) h 1
def HalfIntegrand (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z : G K n) : ℂ := PartialWhittakerCoefficient (χb K true) 1 φ z * φ' z * Φ (lr z)
theorem Hf_cont {φ φ' : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} (h : Continuous φ) (h' : Continuous φ') (hΦ : Rap Φ) :
    Continuous (HalfIntegrand φ φ' Φ) := ((continuous_whittakerCoeff_true h).mul h').mul (continuous_rapidDecay_lastRow hΦ)
theorem fourVectorIntegrand_eq_mul_halfIntegrand (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (φ₁ φ₁' φ₂ φ₂' : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (z y) :
    FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ z y = wt C κ z y * HalfIntegrand φ₁ φ₁' Φ₁ z * HalfIntegrand φ₂ φ₂' Φ₂ y := by
  simp only [FourVectorIntegrand, HalfIntegrand, mul_assoc]
theorem continuous_fourVectorIntegrand (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ) {φ₁ φ₁' φ₂ φ₂' : G K n → ℂ} {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ}
    (c₁ : Continuous φ₁) (c₁' : Continuous φ₁') (c₂ : Continuous φ₂) (c₂' : Continuous φ₂') (r₁ : Rap Φ₁) (r₂ : Rap Φ₂) :
    Continuous fun p : G K n × G K n => FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ p.1 p.2 := by
  simp only [fourVectorIntegrand_eq_mul_halfIntegrand]
  exact ((wt_cont C hκ).mul ((Hf_cont c₁ c₁' r₁).comp continuous_fst)).mul ((Hf_cont c₂ c₂' r₂).comp continuous_snd)
def WhittakerL1Density (σ : ℝ) (φ : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z : G K n) : ℝ :=
  ‖PartialWhittakerCoefficient (χb K true) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ
variable {μ : Measure (G K n)} [μ.IsHaarMeasure] {D : Set (G K n)}
abbrev νD (μ : Measure (G K n)) (D : Set (G K n)) := (μ.restrict D).prod (μ.restrict D)
theorem lam_core (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ) {σ c : ℝ} (c0 : 0 ≤ c)
    (hw : ∀ z y : G K n, ‖wt C κ z y‖ ≤ c * (ad z ^ σ * ad y ^ σ))
    {φ₁ φ₁' φ₂ φ₂' : G K n → ℂ} {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} {B₁ B₂ : ℝ}
    (c₁ : Continuous φ₁) (c₁' : Continuous φ₁') (c₂ : Continuous φ₂) (c₂' : Continuous φ₂') (r₁ : Rap Φ₁) (r₂ : Rap Φ₂)
    (b₁ : ∀ g, ‖φ₁' g‖ ≤ B₁) (b₂ : ∀ g, ‖φ₂' g‖ ≤ B₂)
    (i₁ : IntegrableOn (WhittakerL1Density σ φ₁ Φ₁) D μ) (i₂ : IntegrableOn (WhittakerL1Density σ φ₂ Φ₂) D μ) :
    Integrable (fun p : G K n × G K n => FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ p.1 p.2) (νD μ D) ∧
    ∫ p, ‖FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ p.1 p.2‖ ∂(νD μ D) ≤ c * B₁ * B₂ * ((∫ z in D, WhittakerL1Density σ φ₁ Φ₁ z ∂μ) * ∫ z in D, WhittakerL1Density σ φ₂ Φ₂ z ∂μ) := by
  have B10 : 0 ≤ B₁ := (norm_nonneg _).trans (b₁ 1)
  have B20 : 0 ≤ B₂ := (norm_nonneg _).trans (b₂ 1)
  have dom : Integrable (fun p : G K n × G K n => (c * B₁ * B₂) * (WhittakerL1Density σ φ₁ Φ₁ p.1 * WhittakerL1Density σ φ₂ Φ₂ p.2)) (νD μ D) :=
    (Integrable.mul_prod i₁ i₂).const_mul _
  have cm := (continuous_fourVectorIntegrand C hκ c₁ c₁' c₂ c₂' r₁ r₂).aestronglyMeasurable (μ := νD μ D)
  have pt : ∀ p : G K n × G K n, ‖FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ p.1 p.2‖ ≤ (c * B₁ * B₂) * (WhittakerL1Density σ φ₁ Φ₁ p.1 * WhittakerL1Density σ φ₂ Φ₂ p.2) := fun p => by
    rw [fourVectorIntegrand_eq_mul_halfIntegrand, norm_mul, norm_mul]
    have h1 : ‖HalfIntegrand φ₁ φ₁' Φ₁ p.1‖ ≤ B₁ * (‖PartialWhittakerCoefficient (χb K true) 1 φ₁ p.1‖ * ‖Φ₁ (lr p.1)‖) := by
      rw [HalfIntegrand, norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_left (b₁ p.1) (norm_nonneg (PartialWhittakerCoefficient (χb K true) 1 φ₁ p.1))
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (Φ₁ (lr p.1)))
      linarith
    have h2 : ‖HalfIntegrand φ₂ φ₂' Φ₂ p.2‖ ≤ B₂ * (‖PartialWhittakerCoefficient (χb K true) 1 φ₂ p.2‖ * ‖Φ₂ (lr p.2)‖) := by
      rw [HalfIntegrand, norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_left (b₂ p.2) (norm_nonneg (PartialWhittakerCoefficient (χb K true) 1 φ₂ p.2))
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (Φ₂ (lr p.2)))
      linarith
    have a1 : 0 ≤ ad p.1 ^ σ := Real.rpow_nonneg (RankinSelbergTheory.ad_pos _).le _
    have a2 : 0 ≤ ad p.2 ^ σ := Real.rpow_nonneg (RankinSelbergTheory.ad_pos _).le _
    calc _ ≤ (c * (ad p.1 ^ σ * ad p.2 ^ σ)) * (B₁ * (‖PartialWhittakerCoefficient (χb K true) 1 φ₁ p.1‖ * ‖Φ₁ (lr p.1)‖)) * (B₂ * (‖PartialWhittakerCoefficient (χb K true) 1 φ₂ p.2‖ * ‖Φ₂ (lr p.2)‖)) := by
          gcongr
          exact hw _ _
      _ = _ := by simp only [WhittakerL1Density]; ring
  have int : Integrable (fun p : G K n × G K n => FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ p.1 p.2) (νD μ D) :=
    dom.mono' cm (.of_forall pt)
  refine ⟨int, ?_⟩
  have := integral_mono int.norm dom pt
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_prod_mul (f := WhittakerL1Density σ φ₁ Φ₁) (g := WhittakerL1Density σ φ₂ Φ₂)]
theorem lam_prod {f : G K n → G K n → ℂ} (h : Integrable (fun p : G K n × G K n => f p.1 p.2) (νD μ D)) :
    ∫ z in D, ∫ y in D, f z y ∂μ ∂μ = ∫ p, f p.1 p.2 ∂(νD μ D) := (integral_prod _ h).symm
end TermwiseIntegrationLemmas
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace TermwiseIntegrationLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sum_ab {ι : Type} {a b : ι → ℝ} (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i) (ha : Summable fun i => a i ^ 2)
    (hb : Summable fun i => b i ^ 2) : Summable fun i => a i * b i :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (a0 i) (b0 i))
    (fun i => by nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i), sq_nonneg (b i)]) (ha.add hb)
theorem hasSum_doubleWhittakerCoefficient_true {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (z y : G K n) :
    (Summable fun i => ‖PartialWhittakerCoefficient (χb K true) 1 (φ i) z * PartialWhittakerCoefficient (χb K true) 1 (st (ψ i)) y‖) ∧
    HasSum (fun i => PartialWhittakerCoefficient (χb K true) 1 (φ i) z * PartialWhittakerCoefficient (χb K true) 1 (st (ψ i)) y) (WW true k z y) := by
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  have := hc
  obtain ⟨a, b, hab, sa, sb⟩ := hm 0
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) true
  have na : ∀ i x, ‖φ i x‖ ≤ a i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).1 x
  have nb : ∀ i x, ‖ψ i x‖ ≤ b i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).2 x
  have ns : ∀ i x, ‖st (ψ i) x‖ ≤ b i := fun i x => by rw [st_apply, RCLike.norm_conj]; exact nb i _
  have a0 : ∀ i, 0 ≤ a i := fun i => (norm_nonneg _).trans (na i 1)
  have b0 : ∀ i, 0 ≤ b i := fun i => (norm_nonneg _).trans (nb i 1)
  have sab := sum_ab a0 b0 sa sb
  have cs : ∀ i, Continuous (st (ψ i)) := fun i => (sc_st (hU i).2.1).cont
  have cφ : ∀ i, Continuous (φ i) := fun i => (hU i).1.cont
  have nw : ∀ i, ‖PartialWhittakerCoefficient (χb K true) 1 (st (ψ i)) y‖ ≤ b i := fun i => norm_whittakerCoeff_le hχ (ns i) y
  have s1 : ∀ x, HasSum (fun i => φ i x * PartialWhittakerCoefficient (χb K true) 1 (st (ψ i)) y) (PartialWhittakerCoefficient (χb K true) 1 (fun y' => k x (iT y')) y) := fun x => by
    have := hasSum_whittakerCoeff hχ (h := fun i y' => φ i x * st (ψ i) y') (f := fun y' => k x (iT y')) (c := fun i => a i * b i)
      (fun i => continuous_const.mul (cs i))
      (fun i y' => by rw [norm_mul]; exact mul_le_mul (na i x) (ns i y') (norm_nonneg _) (a0 i))
      sab (fun y' => hsum x (iT y')) y
    simpa only [whittakerCoeff_const_mul] using this
  have s2 := hasSum_whittakerCoeff hχ (h := fun i x => φ i x * PartialWhittakerCoefficient (χb K true) 1 (st (ψ i)) y)
    (f := fun x => PartialWhittakerCoefficient (χb K true) 1 (fun y' => k x (iT y')) y) (c := fun i => a i * b i)
    (fun i => (cφ i).mul continuous_const)
    (fun i x => by rw [norm_mul]; exact mul_le_mul (na i x) (nw i) (norm_nonneg _) (a0 i)) sab s1 z
  simp only [whittakerCoeff_mul_const] at s2
  refine ⟨Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) sab, s2⟩
  rw [norm_mul]
  exact mul_le_mul (norm_whittakerCoeff_le hχ (na i) z) (nw i) (norm_nonneg _) (a0 i)
theorem k_hs {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (z y : G K n) :
    (Summable fun i => ‖φ i z * st (ψ i) y‖) ∧ HasSum (fun i => φ i z * st (ψ i) y) (k z (iT y)) := by
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  obtain ⟨a, b, hab, sa, sb⟩ := hm 0
  have na : ∀ i x, ‖φ i x‖ ≤ a i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).1 x
  have nb : ∀ i x, ‖ψ i x‖ ≤ b i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).2 x
  have a0 : ∀ i, 0 ≤ a i := fun i => (norm_nonneg _).trans (na i 1)
  have b0 : ∀ i, 0 ≤ b i := fun i => (norm_nonneg _).trans (nb i 1)
  refine ⟨Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (sum_ab a0 b0 sa sb), hsum z (iT y)⟩
  rw [norm_mul, st_apply, RCLike.norm_conj]
  exact mul_le_mul (na i _) (nb i _) (norm_nonneg _) (a0 i)
theorem hs_prod {ι₁ ι₂ : Type} {A : ι₁ → ℂ} {B : ι₂ → ℂ} {a b : ℂ} (w : ℂ) (n₁ : Summable fun i => ‖A i‖) (h₁ : HasSum A a)
    (n₂ : Summable fun i => ‖B i‖) (h₂ : HasSum B b) : HasSum (fun p : ι₁ × ι₂ => w * (A p.1 * B p.2)) (w * (a * b)) :=
  (HasSum.mul h₁ h₂ (summable_mul_of_summable_norm n₁ n₂)).mul_left w
theorem al₁ (w a b p q x y : ℂ) : w * (a * p * x) * (b * q * y) = w * x * y * ((a * b) * (p * q)) := by ring
theorem al₂ (w a b x y : ℂ) : w * a * b * x * y = w * x * y * (a * b) := by ring
theorem hasSum_fourVectorIntegrand {ι₁ ι₂ : Type} {C : UnitaryIdeleCharacterPair K} {κ : ℝ → ℂ} {k₁ k₂ : G K n → G K n → ℂ} {φ₁ ψ₁ : ι₁ → G K n → ℂ} {φ₂ ψ₂ : ι₂ → G K n → ℂ}
    (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂) (z y : G K n) :
    HasSum (fun p : ι₁ × ι₂ => FourVectorIntegrand C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ z y) (TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂ z y) := by
  obtain ⟨n₁, h₁⟩ := hasSum_doubleWhittakerCoefficient_true e₁ z y
  obtain ⟨n₂, h₂⟩ := k_hs e₂ z y
  have := hs_prod (wt C κ z y * Φ₁ (lr z) * Φ₂ (lr y)) n₁ h₁ n₂ h₂
  have e2 : TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂ z y = _ := al₂ _ _ _ _ _
  rw [e2]
  have e1 : (fun p : ι₁ × ι₂ => FourVectorIntegrand C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ z y) = _ :=
    funext fun p => al₁ _ _ _ _ _ _ _
  rw [e1]
  exact this
theorem termwiseIntegration_of_whittaker_L1_aux (h : WhittakerL1Bound) : TermwiseIntegration := by
  intro K _ _ n hn C μ D κ k₁ k₂ ι₁ ι₂ φ₁ ψ₁ φ₂ ψ₂ Φ₁ Φ₂ hμ hD hκ e₁ e₂ r₁ r₂
  have := hμ
  have := e₁.1
  have := e₂.1
  obtain ⟨σ, hσ⟩ := h K n hn
  obtain ⟨c, c0, hw⟩ := wt_bd (n := n) C hκ σ
  obtain ⟨U, Uo, hU⟩ := e₁.2.1
  obtain ⟨V, Vo, hV⟩ := e₂.2.1
  obtain ⟨U', U'o, hU'⟩ := RankinSelbergTheory.EqualRankIntegral.exists_open_subgroup_fix_inverseTranspose Uo
  obtain ⟨m₁, C₁, h₁⟩ := hσ μ D U Φ₁ hμ hD Uo r₁ σ le_rfl
  obtain ⟨m₂, C₂, h₂⟩ := hσ μ D U' Φ₂ hμ hD U'o r₂ σ le_rfl
  obtain ⟨c₂, c₂0, hti⟩ := RankinSelbergTheory.EqualRankIntegral.exists_sem_bound_ti (K := K) (n := n) (max m₁ m₂)
  obtain ⟨a, b, hab, sa, sb⟩ := e₁.2.2.1 (max m₁ m₂)
  obtain ⟨a', b', hab', sa', sb'⟩ := e₂.2.2.1 0
  have a0 : ∀ i, 0 ≤ a i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab i).1
  have b0 : ∀ i, 0 ≤ b i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab i).2
  have a0' : ∀ i, 0 ≤ a' i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab' i).1
  have b0' : ∀ i, 0 ≤ b' i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab' i).2
  let F : ι₁ × ι₂ → G K n × G K n → ℂ := fun p x => FourVectorIntegrand C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ x.1 x.2
  have core : ∀ p, Integrable (F p) (νD μ D) ∧
      ∫ x, ‖F p x‖ ∂(νD μ D) ≤ (c * C₁ * C₂ * c₂) * ((a p.1 * b p.1) * (a' p.2 * b' p.2)) := fun p => by
    have S₁ := (hU p.1).1
    have S₂ : IsSmoothBoundedCuspidal (st (ψ₁ p.1)) := sc_st (hU p.1).2.1
    have T₁ := h₁ true (φ₁ p.1) (a p.1) S₁ (hU p.1).2.2.1 (RankinSelbergTheory.A1.RightDerivativesBounded.mono (hab p.1).1 (le_max_left _ _) le_rfl)
    have T₂ := h₂ true (st (ψ₁ p.1)) (c₂ * b p.1) S₂ (hU' _ (fix_star (hU p.1).2.2.2))
      (RankinSelbergTheory.A1.RightDerivativesBounded.mono (hti _ _ (RankinSelbergTheory.L2.sc_star (hU p.1).2.1).sm (seminormBound_star (hab p.1).2)) (le_max_right _ _) le_rfl)
    have R := lam_core (μ := μ) (D := D) C hκ c0 hw (φ₁' := φ₂ p.2) (φ₂' := st (ψ₂ p.2)) (B₁ := a' p.2) (B₂ := b' p.2)
      S₁.cont (hV p.2).1.cont S₂.cont (sc_st (hV p.2).2.1).cont r₁ r₂
      (fun g => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab' p.2).1 g)
      (fun g => by rw [st_apply, RCLike.norm_conj]; exact RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab' p.2).2 _) T₁.1 T₂.1
    refine ⟨R.1, R.2.trans ?_⟩
    have I₁ : 0 ≤ ∫ z in D, WhittakerL1Density σ (φ₁ p.1) Φ₁ z ∂μ := integral_nonneg fun z => by
      have := Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le σ
      simp only [WhittakerL1Density]; positivity
    have I₂ : 0 ≤ ∫ z in D, WhittakerL1Density σ (st (ψ₁ p.1)) Φ₂ z ∂μ := integral_nonneg fun z => by
      have := Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le σ
      simp only [WhittakerL1Density]; positivity
    have P := mul_le_mul T₁.2 T₂.2 I₂ (I₁.trans T₁.2)
    have := mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg c0 (a0' p.2)) (b0' p.2))
    refine this.trans (le_of_eq ?_)
    ring
  have sm : Summable fun p : ι₁ × ι₂ => ∫ x, ‖F p x‖ ∂(νD μ D) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) (fun p => (core p).2) ?_
    exact (Summable.mul_of_nonneg (sum_ab a0 b0 sa sb) (sum_ab a0' b0' sa' sb')
      (fun i => mul_nonneg (a0 i) (b0 i)) (fun i => mul_nonneg (a0' i) (b0' i))).mul_left _
  obtain ⟨int, hsum⟩ := hs_int (fun p => (core p).1) sm
    (g := fun x : G K n × G K n => TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂ x.1 x.2) fun x => hasSum_fourVectorIntegrand Φ₁ Φ₂ e₁ e₂ x.1 x.2
  refine ⟨int, ?_⟩
  rw [lam_prod (f := TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂) int]
  convert hsum using 2 with p
  exact lam_prod (f := FourVectorIntegrand C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂) (core p).1
end TermwiseIntegrationLemmas
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace TermwiseIntegrationLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap)
open DedekindConjecture (Pure)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def WhittakerL1BoundAt (K : Type) [Field K] [NumberField K] (n : ℕ) (σ : ℝ) : Prop :=
  ∀ (μ : Measure (G K n)) D (U : Subgroup (GF K n)) (Φ : AdelicRowVector K (Fin n) → ℂ), μ.IsHaarMeasure →
  IsRationalFundamentalDomain 0 μ D → IsOpen (U : Set (GF K n)) → Rap Φ → ∀ σ' ≥ σ, ∃ (m : ℕ) (C : ℝ), ∀ b (φ : G K n → ℂ) B, IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ m B φ →
    IntegrableOn (fun z => ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ') D μ ∧
    ∫ z in D, ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ' ∂μ ≤ C * B
variable {σ : ℝ} {μ : Measure (G K n)} [μ.IsHaarMeasure] {D : Set (G K n)}
theorem lam_bd (hσ : WhittakerL1BoundAt K n σ) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ)
    {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} (r₁ : Rap Φ₁) (r₂ : Rap Φ₂) {U : Subgroup (GF K n)} (Uo : IsOpen (U : Set (GF K n))) :
    ∃ (m : ℕ) (Cs : ℝ), 0 ≤ Cs ∧ ∀ (a b c d : G K n → ℂ) (Ba Bb Bc Bd : ℝ), IsSmoothBoundedCuspidal a → IsSmoothBoundedCuspidal b → IsSmoothBoundedCuspidal c → IsSmoothBoundedCuspidal d → Fix U a → Fix U c →
      RightDerivativesBounded₂ m Ba a → RightDerivativesBounded₂ m Bb b → RightDerivativesBounded₂ m Bc c → RightDerivativesBounded₂ m Bd d →
      Integrable (fun p : G K n × G K n => FourVectorIntegrand C κ a b c d Φ₁ Φ₂ p.1 p.2) (νD μ D) ∧
      ‖Lam C μ D κ a b c d Φ₁ Φ₂‖ ≤ Cs * Ba * Bb * Bc * Bd := by
  obtain ⟨c₀, c0, hw⟩ := wt_bd (n := n) C hκ σ
  obtain ⟨m₁, C₁, h₁⟩ := hσ μ D U Φ₁ hμ hD Uo r₁ σ le_rfl
  obtain ⟨m₂, C₂, h₂⟩ := hσ μ D U Φ₂ hμ hD Uo r₂ σ le_rfl
  refine ⟨max m₁ m₂, c₀ * |C₁| * |C₂|, by positivity, fun a b c d Ba Bb Bc Bd sa sb sc sd fa fc ha hb hc hd => ?_⟩
  have T₁ := h₁ true a Ba sa fa (RankinSelbergTheory.A1.RightDerivativesBounded.mono ha (le_max_left _ _) le_rfl)
  have T₂ := h₂ true c Bc sc fc (RankinSelbergTheory.A1.RightDerivativesBounded.mono hc (le_max_right _ _) le_rfl)
  have R := lam_core (μ := μ) (D := D) C hκ c0 hw (φ₁' := b) (φ₂' := d) (B₁ := Bb) (B₂ := Bd)
    sa.cont sb.cont sc.cont sd.cont r₁ r₂ (RankinSelbergTheory.A1.RightDerivativesBounded.norm hb) (RankinSelbergTheory.A1.RightDerivativesBounded.norm hd) T₁.1 T₂.1
  refine ⟨R.1, ?_⟩
  rw [Lam, lam_prod (f := FourVectorIntegrand C κ a b c d Φ₁ Φ₂) R.1]
  refine (norm_integral_le_integral_norm _).trans (R.2.trans ?_)
  have I₁ : 0 ≤ ∫ z in D, WhittakerL1Density σ a Φ₁ z ∂μ := integral_nonneg fun z => by
    have := Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le σ
    simp only [WhittakerL1Density]; positivity
  have I₂ : 0 ≤ ∫ z in D, WhittakerL1Density σ c Φ₂ z ∂μ := integral_nonneg fun z => by
    have := Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le σ
    simp only [WhittakerL1Density]; positivity
  have a0 := RankinSelbergTheory.A1.RightDerivativesBounded.nn ha
  have b0 := RankinSelbergTheory.A1.RightDerivativesBounded.nn hb
  have c0' := RankinSelbergTheory.A1.RightDerivativesBounded.nn hc
  have d0 := RankinSelbergTheory.A1.RightDerivativesBounded.nn hd
  have e₁ : ∫ z in D, WhittakerL1Density σ a Φ₁ z ∂μ ≤ |C₁| * Ba := T₁.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) a0)
  have e₂ : ∫ z in D, WhittakerL1Density σ c Φ₂ z ∂μ ≤ |C₂| * Bc := T₂.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) c0')
  have P := mul_le_mul e₁ e₂ I₂ (I₁.trans e₁)
  have := mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg c0 b0) d0)
  refine this.trans (le_of_eq ?_)
  ring
theorem lam_int (hσ : WhittakerL1BoundAt K n σ) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ)
    {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} (r₁ : Rap Φ₁) (r₂ : Rap Φ₂) {a b c d : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sb : IsSmoothBoundedCuspidal b) (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d) :
    Integrable (fun p : G K n × G K n => FourVectorIntegrand C κ a b c d Φ₁ Φ₂ p.1 p.2) (νD μ D) := by
  obtain ⟨V, Vo, hV⟩ := sa.lev
  obtain ⟨W, Wo, hW⟩ := sc.lev
  obtain ⟨m, Cs, -, h⟩ := lam_bd hσ hμ hD C hκ r₁ r₂ (U := V ⊓ W) (Vo.inter Wo)
  obtain ⟨Ba, ha⟩ := sa.bd m
  obtain ⟨Bb, hb⟩ := sb.bd m
  obtain ⟨Bc, hc⟩ := sc.bd m
  obtain ⟨Bd, hd⟩ := sd.bd m
  exact (h a b c d Ba Bb Bc Bd sa sb sc sd (fix_mono hV inf_le_left) (fix_mono hW inf_le_right) ha hb hc hd).1
theorem comb {f f₁ f₂ : G K n → G K n → ℂ} (s : ℂ) (i₁ : Integrable (fun p : G K n × G K n => f₁ p.1 p.2) (νD μ D))
    (i₂ : Integrable (fun p : G K n × G K n => f₂ p.1 p.2) (νD μ D)) (h : ∀ z y, f z y = f₁ z y + s * f₂ z y) :
    ∫ z in D, ∫ y in D, f z y ∂μ ∂μ = (∫ z in D, ∫ y in D, f₁ z y ∂μ ∂μ) + s * ∫ z in D, ∫ y in D, f₂ z y ∂μ ∂μ := by
  have e : f = fun z y => f₁ z y + s * f₂ z y := funext fun z => funext fun y => h z y
  have i := i₁.add (i₂.const_mul s)
  have i' : Integrable (fun p : G K n × G K n => f p.1 p.2) (νD μ D) := by rw [e]; exact i
  rw [lam_prod i', lam_prod i₁, lam_prod i₂, e, integral_add i₁ (i₂.const_mul s), integral_const_mul]
theorem whittakerCoeff_add_smul {x y : G K n → ℂ} (cx : Continuous x) (cy : Continuous y) (s : ℂ) (g : G K n) :
    PartialWhittakerCoefficient (χb K true) 1 (x + s • y) g = PartialWhittakerCoefficient (χb K true) 1 x g + s * PartialWhittakerCoefficient (χb K true) 1 y g := by
  have : Continuous (s • y) := continuous_const.mul cy
  rw [RankinSelbergTheory.H.partialWhittakerCoefficient_add (RankinSelbergTheory.L2.ps_χb true) cx this, RankinSelbergTheory.H.partialWhittakerCoefficient_smul]
  rfl
section lin
variable (hσ : WhittakerL1BoundAt K n σ) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ)
    {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} (r₁ : Rap Φ₁) (r₂ : Rap Φ₂) {a b c d x y : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sb : IsSmoothBoundedCuspidal b) (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d)
    (sx : IsSmoothBoundedCuspidal x) (sy : IsSmoothBoundedCuspidal y) (s : ℂ)
include hσ hμ hD hκ r₁ r₂ sa sb sc sd sx sy
theorem fourVectorIntegral_add_smul_first : Lam C μ D κ (x + s • y) b c d Φ₁ Φ₂ = Lam C μ D κ x b c d Φ₁ Φ₂ + s * Lam C μ D κ y b c d Φ₁ Φ₂ :=
  comb s (lam_int hσ hμ hD C hκ r₁ r₂ sx sb sc sd) (lam_int hσ hμ hD C hκ r₁ r₂ sy sb sc sd) fun z w => by
    simp only [FourVectorIntegrand, whittakerCoeff_add_smul sx.cont sy.cont]; ring
theorem fourVectorIntegral_add_smul_second : Lam C μ D κ a (x + s • y) c d Φ₁ Φ₂ = Lam C μ D κ a x c d Φ₁ Φ₂ + s * Lam C μ D κ a y c d Φ₁ Φ₂ :=
  comb s (lam_int hσ hμ hD C hκ r₁ r₂ sa sx sc sd) (lam_int hσ hμ hD C hκ r₁ r₂ sa sy sc sd) fun z w => by
    simp only [FourVectorIntegrand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem fourVectorIntegral_add_smul_third : Lam C μ D κ a b (x + s • y) d Φ₁ Φ₂ = Lam C μ D κ a b x d Φ₁ Φ₂ + s * Lam C μ D κ a b y d Φ₁ Φ₂ :=
  comb s (lam_int hσ hμ hD C hκ r₁ r₂ sa sb sx sd) (lam_int hσ hμ hD C hκ r₁ r₂ sa sb sy sd) fun z w => by
    simp only [FourVectorIntegrand, whittakerCoeff_add_smul sx.cont sy.cont]; ring
theorem fourVectorIntegral_add_smul_fourth : Lam C μ D κ a b c (x + s • y) Φ₁ Φ₂ = Lam C μ D κ a b c x Φ₁ Φ₂ + s * Lam C μ D κ a b c y Φ₁ Φ₂ :=
  comb s (lam_int hσ hμ hD C hκ r₁ r₂ sa sb sc sx) (lam_int hσ hμ hD C hκ r₁ r₂ sa sb sc sy) fun z w => by
    simp only [FourVectorIntegrand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
end lin
theorem functional_eq_zero_of_apx_of_pureG {b : Bool} {π : Cusp K (Fin n)} {L : (G K n → ℂ) → ℂ}
    (hl : ∀ x y (s : ℂ), IsSmoothBoundedCuspidal x → IsSmoothBoundedCuspidal y → L (x + s • y) = L x + s * L y)
    (hc : ∀ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) → ∃ (m : ℕ) (C : ℝ), ∀ x B, IsSmoothBoundedCuspidal x → Fix U x → RightDerivativesBounded₂ m B x → ‖L x‖ ≤ C * B)
    (h0 : ∀ x, IsPureWithGoodArchFactor b π x → L x = 0) {φ : G K n → ℂ} (h : IsSharpGaugeLimit b π φ) : L φ = 0 := by
  obtain ⟨s, U, Uo, fU, ap⟩ := h
  have z0 : IsSmoothBoundedCuspidal (0 : G K n → ℂ) := by simpa using CyclicBaseChange.I.ConvolvedKernels.sc_c s 0
  have L0 : L 0 = 0 := by
    have := hl 0 0 1 z0 z0
    simpa using this
  have sp : ∀ x ∈ Submodule.span ℂ {ψ | IsPureWithGoodArchFactor b π ψ}, IsSmoothBoundedCuspidal x ∧ L x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨w, W, p, g⟩ := id h
      exact ⟨p.2.1, h0 x h⟩
    | zero => exact ⟨z0, L0⟩
    | add x y _ _ hx hy =>
      refine ⟨CyclicBaseChange.I.ConvolvedKernels.sc_a hx.1 hy.1, ?_⟩
      have := hl x y 1 hx.1 hy.1
      simpa [hx.2, hy.2] using this
    | smul c x _ hx =>
      refine ⟨CyclicBaseChange.I.ConvolvedKernels.sc_c hx.1 c, ?_⟩
      have := hl 0 x c z0 hx.1
      simpa [L0, hx.2] using this
  obtain ⟨m, C, hC⟩ := hc U Uo
  have key : ∀ ε > (0 : ℝ), ‖L φ‖ ≤ |C| * ε := fun ε hε => by
    obtain ⟨φ', m', sφ, fφ, se⟩ := ap m ε hε
    have sd : IsSmoothBoundedCuspidal (φ - φ') := by
      have := CyclicBaseChange.I.ConvolvedKernels.sc_a s (CyclicBaseChange.I.ConvolvedKernels.sc_c sφ (-1))
      simpa [sub_eq_add_neg] using this
    have e := hl φ' (φ - φ') 1 sφ sd
    have e' : φ' + (1 : ℂ) • (φ - φ') = φ := by simp
    rw [e', (sp φ' m').2, zero_add, one_mul] at e
    rw [e]
    have fd : Fix U (φ - φ') := fun u hu g => by simp only [Pi.sub_apply, fU u hu, fφ u hu]
    exact (hC _ _ sd fd se).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le)
  have : ‖L φ‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    have := key (ε / (|C| + 1)) (by positivity)
    refine this.trans ?_
    rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  exact norm_le_zero_iff.1 this
end TermwiseIntegrationLemmas
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace TermwiseIntegrationLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def LL (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) (D : Set (G K n)) (κ : ℝ → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (a b c d : G K n → ℂ) : ℂ :=
  Lam C μ D κ a b c d Φ₁ Φ₂ - Lam C.dual μ D (fun x => κ (-x)) (ti c) (ti d) (ti a) (ti b) (FT Φ₂) (FT Φ₁)
theorem fourVectorIdentity_iff_eq_zero {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K n)} {D : Set (G K n)} {κ : ℝ → ℂ} {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} {a b c d : G K n → ℂ} :
    FourVectorIdentity C μ D κ a b c d Φ₁ Φ₂ ↔ LL C μ D κ Φ₁ Φ₂ a b c d = 0 := sub_eq_zero.symm
theorem ti_add_smul (x y : G K n → ℂ) (s : ℂ) : ti (x + s • y) = ti x + s • ti y := rfl
variable {σ : ℝ} {μ : Measure (G K n)} [μ.IsHaarMeasure] {D : Set (G K n)}
section main
variable (hσ : WhittakerL1BoundAt K n σ) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ)
    {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} (s₁ : RapidDecayWithFourier Φ₁) (s₂ : RapidDecayWithFourier Φ₂)
include hσ hμ hD hκ s₁ s₂
theorem exists_norm_LL_le_mul {U : Subgroup (GF K n)} (Uo : IsOpen (U : Set (GF K n))) :
    ∃ (m : ℕ) (Cs : ℝ), ∀ (a b c d : G K n → ℂ) (Ba Bb Bc Bd : ℝ), IsSmoothBoundedCuspidal a → IsSmoothBoundedCuspidal b → IsSmoothBoundedCuspidal c → IsSmoothBoundedCuspidal d → Fix U a → Fix U c →
      RightDerivativesBounded₂ m Ba a → RightDerivativesBounded₂ m Bb b → RightDerivativesBounded₂ m Bc c → RightDerivativesBounded₂ m Bd d → ‖LL C μ D κ Φ₁ Φ₂ a b c d‖ ≤ Cs * Ba * Bb * Bc * Bd := by
  obtain ⟨U', U'o, hU'⟩ := RankinSelbergTheory.EqualRankIntegral.exists_open_subgroup_fix_inverseTranspose Uo
  obtain ⟨m₁, C₁, C₁0, h₁⟩ := lam_bd hσ hμ hD C hκ s₁.1 s₂.1 Uo
  obtain ⟨m₂, C₂, C₂0, h₂⟩ := lam_bd hσ hμ hD C.dual (kap_neg hκ) s₂.2 s₁.2 U'o
  obtain ⟨c₀, c0, ht⟩ := RankinSelbergTheory.EqualRankIntegral.exists_sem_bound_ti (K := K) (n := n) (max m₁ m₂)
  refine ⟨max m₁ m₂, C₁ + C₂ * c₀ ^ 4, fun a b c d Ba Bb Bc Bd sa sb sc sd fa fc ha hb hc hd => ?_⟩
  have l : ∀ {B : ℝ} {x : G K n → ℂ}, RightDerivativesBounded₂ (max m₁ m₂) B x → RightDerivativesBounded₂ m₁ B x := fun h => RankinSelbergTheory.A1.RightDerivativesBounded.mono h (le_max_left _ _) le_rfl
  have t : ∀ {B : ℝ} {x : G K n → ℂ}, IsSmoothBoundedCuspidal x → RightDerivativesBounded₂ (max m₁ m₂) B x → RightDerivativesBounded₂ m₂ (c₀ * B) (ti x) := fun s h =>
    RankinSelbergTheory.A1.RightDerivativesBounded.mono (ht _ _ s.sm h) (le_max_right _ _) le_rfl
  have L := (h₁ a b c d Ba Bb Bc Bd sa sb sc sd fa fc (l ha) (l hb) (l hc) (l hd)).2
  have R := (h₂ (ti c) (ti d) (ti a) (ti b) _ _ _ _ (RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose sc) (RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose sd) (RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose sa) (RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose sb)
    (hU' _ fc) (hU' _ fa) (t sc hc) (t sd hd) (t sa ha) (t sb hb)).2
  refine (norm_sub_le _ _).trans ((add_le_add L R).trans (le_of_eq ?_))
  ring
theorem ll1 {b c d : G K n → ℂ} (sb : IsSmoothBoundedCuspidal b) (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d) (x y : G K n → ℂ) (t : ℂ) (sx : IsSmoothBoundedCuspidal x) (sy : IsSmoothBoundedCuspidal y) :
    LL C μ D κ Φ₁ Φ₂ (x + t • y) b c d = LL C μ D κ Φ₁ Φ₂ x b c d + t * LL C μ D κ Φ₁ Φ₂ y b c d := by
  have i := fun {z : G K n → ℂ} (h : IsSmoothBoundedCuspidal z) => RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose h
  have A := fourVectorIntegral_add_smul_first hσ hμ hD C hκ s₁.1 s₂.1 sx sb sc sd sx sy t
  have B := fourVectorIntegral_add_smul_third hσ hμ hD C.dual (kap_neg hκ) s₂.2 s₁.2 (i sc) (i sd) (i sx) (i sb) (i sx) (i sy) t
  simp only [LL, ti_add_smul, A, B]; ring
theorem ll2 {a c d : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d) (x y : G K n → ℂ) (t : ℂ) (sx : IsSmoothBoundedCuspidal x) (sy : IsSmoothBoundedCuspidal y) :
    LL C μ D κ Φ₁ Φ₂ a (x + t • y) c d = LL C μ D κ Φ₁ Φ₂ a x c d + t * LL C μ D κ Φ₁ Φ₂ a y c d := by
  have i := fun {z : G K n → ℂ} (h : IsSmoothBoundedCuspidal z) => RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose h
  have A := fourVectorIntegral_add_smul_second hσ hμ hD C hκ s₁.1 s₂.1 sa sx sc sd sx sy t
  have B := fourVectorIntegral_add_smul_fourth hσ hμ hD C.dual (kap_neg hκ) s₂.2 s₁.2 (i sc) (i sd) (i sa) (i sx) (i sx) (i sy) t
  simp only [LL, ti_add_smul, A, B]; ring
theorem ll3 {a b d : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sb : IsSmoothBoundedCuspidal b) (sd : IsSmoothBoundedCuspidal d) (x y : G K n → ℂ) (t : ℂ) (sx : IsSmoothBoundedCuspidal x) (sy : IsSmoothBoundedCuspidal y) :
    LL C μ D κ Φ₁ Φ₂ a b (x + t • y) d = LL C μ D κ Φ₁ Φ₂ a b x d + t * LL C μ D κ Φ₁ Φ₂ a b y d := by
  have i := fun {z : G K n → ℂ} (h : IsSmoothBoundedCuspidal z) => RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose h
  have A := fourVectorIntegral_add_smul_third hσ hμ hD C hκ s₁.1 s₂.1 sa sb sx sd sx sy t
  have B := fourVectorIntegral_add_smul_first hσ hμ hD C.dual (kap_neg hκ) s₂.2 s₁.2 (i sx) (i sd) (i sa) (i sb) (i sx) (i sy) t
  simp only [LL, ti_add_smul, A, B]; ring
theorem ll4 {a b c : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sb : IsSmoothBoundedCuspidal b) (sc : IsSmoothBoundedCuspidal c) (x y : G K n → ℂ) (t : ℂ) (sx : IsSmoothBoundedCuspidal x) (sy : IsSmoothBoundedCuspidal y) :
    LL C μ D κ Φ₁ Φ₂ a b c (x + t • y) = LL C μ D κ Φ₁ Φ₂ a b c x + t * LL C μ D κ Φ₁ Φ₂ a b c y := by
  have i := fun {z : G K n → ℂ} (h : IsSmoothBoundedCuspidal z) => RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose h
  have A := fourVectorIntegral_add_smul_fourth hσ hμ hD C hκ s₁.1 s₂.1 sa sb sc sx sx sy t
  have B := fourVectorIntegral_add_smul_second hσ hμ hD C.dual (kap_neg hκ) s₂.2 s₁.2 (i sc) (i sx) (i sa) (i sb) (i sx) (i sy) t
  simp only [LL, ti_add_smul, A, B]; ring
theorem cc1 {b c d : G K n → ℂ} (sb : IsSmoothBoundedCuspidal b) (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d) (U : Subgroup (GF K n)) (Uo : IsOpen (U : Set (GF K n))) :
    ∃ (m : ℕ) (Cs : ℝ), ∀ x B, IsSmoothBoundedCuspidal x → Fix U x → RightDerivativesBounded₂ m B x → ‖LL C μ D κ Φ₁ Φ₂ x b c d‖ ≤ Cs * B := by
  obtain ⟨V, Vo, hV⟩ := sc.lev
  obtain ⟨m, Cs, h⟩ := exists_norm_LL_le_mul hσ hμ hD C hκ s₁ s₂ (U := U ⊓ V) (Uo.inter Vo)
  obtain ⟨Bb, hb⟩ := sb.bd m
  obtain ⟨Bc, hc⟩ := sc.bd m
  obtain ⟨Bd, hd⟩ := sd.bd m
  exact ⟨m, Cs * Bb * Bc * Bd, fun x B sx fx hx => (h x b c d B Bb Bc Bd sx sb sc sd (fix_mono fx inf_le_left)
    (fix_mono hV inf_le_right) hx hb hc hd).trans (le_of_eq (by ring))⟩
theorem cc2 {a c d : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d) (U : Subgroup (GF K n)) (Uo : IsOpen (U : Set (GF K n))) :
    ∃ (m : ℕ) (Cs : ℝ), ∀ x B, IsSmoothBoundedCuspidal x → Fix U x → RightDerivativesBounded₂ m B x → ‖LL C μ D κ Φ₁ Φ₂ a x c d‖ ≤ Cs * B := by
  obtain ⟨V, Vo, hV⟩ := sa.lev
  obtain ⟨W, Wo, hW⟩ := sc.lev
  obtain ⟨m, Cs, h⟩ := exists_norm_LL_le_mul hσ hμ hD C hκ s₁ s₂ (U := V ⊓ W) (Vo.inter Wo)
  obtain ⟨Ba, ha⟩ := sa.bd m
  obtain ⟨Bc, hc⟩ := sc.bd m
  obtain ⟨Bd, hd⟩ := sd.bd m
  exact ⟨m, Cs * Ba * Bc * Bd, fun x B sx fx hx => (h a x c d Ba B Bc Bd sa sx sc sd (fix_mono hV inf_le_left)
    (fix_mono hW inf_le_right) ha hx hc hd).trans (le_of_eq (by ring))⟩
theorem cc3 {a b d : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sb : IsSmoothBoundedCuspidal b) (sd : IsSmoothBoundedCuspidal d) (U : Subgroup (GF K n)) (Uo : IsOpen (U : Set (GF K n))) :
    ∃ (m : ℕ) (Cs : ℝ), ∀ x B, IsSmoothBoundedCuspidal x → Fix U x → RightDerivativesBounded₂ m B x → ‖LL C μ D κ Φ₁ Φ₂ a b x d‖ ≤ Cs * B := by
  obtain ⟨V, Vo, hV⟩ := sa.lev
  obtain ⟨m, Cs, h⟩ := exists_norm_LL_le_mul hσ hμ hD C hκ s₁ s₂ (U := U ⊓ V) (Uo.inter Vo)
  obtain ⟨Ba, ha⟩ := sa.bd m
  obtain ⟨Bb, hb⟩ := sb.bd m
  obtain ⟨Bd, hd⟩ := sd.bd m
  exact ⟨m, Cs * Ba * Bb * Bd, fun x B sx fx hx => (h a b x d Ba Bb B Bd sa sb sx sd (fix_mono hV inf_le_right)
    (fix_mono fx inf_le_left) ha hb hx hd).trans (le_of_eq (by ring))⟩
theorem cc4 {a b c : G K n → ℂ} (sa : IsSmoothBoundedCuspidal a) (sb : IsSmoothBoundedCuspidal b) (sc : IsSmoothBoundedCuspidal c) (U : Subgroup (GF K n)) (Uo : IsOpen (U : Set (GF K n))) :
    ∃ (m : ℕ) (Cs : ℝ), ∀ x B, IsSmoothBoundedCuspidal x → Fix U x → RightDerivativesBounded₂ m B x → ‖LL C μ D κ Φ₁ Φ₂ a b c x‖ ≤ Cs * B := by
  obtain ⟨V, Vo, hV⟩ := sa.lev
  obtain ⟨W, Wo, hW⟩ := sc.lev
  obtain ⟨m, Cs, h⟩ := exists_norm_LL_le_mul hσ hμ hD C hκ s₁ s₂ (U := V ⊓ W) (Vo.inter Wo)
  obtain ⟨Ba, ha⟩ := sa.bd m
  obtain ⟨Bb, hb⟩ := sb.bd m
  obtain ⟨Bc, hc⟩ := sc.bd m
  exact ⟨m, Cs * Ba * Bb * Bc, fun x B sx fx hx => (h a b c x Ba Bb Bc B sa sb sc sx (fix_mono hV inf_le_left)
    (fix_mono hW inf_le_right) ha hb hc hx).trans (le_of_eq (by ring))⟩
end main
theorem pure_sc {b : Bool} {π : Cusp K (Fin n)} {φ : G K n → ℂ} (h : IsPureWithGoodArchFactor b π φ) : IsSmoothBoundedCuspidal φ := by
  obtain ⟨w, W, p, g⟩ := h
  exact p.2.1
theorem lim' (h : WhittakerL1Bound) : SpectralPassageToLimit := by
  intro K _ _ n hn C μ D κ σ' τ Φ₁ Φ₂ hμ hD hκ s₁ s₂ hQ φ₁ φ₁' φ₂ φ₂' a₁ a₁' a₂ a₂'
  have := hμ
  obtain ⟨σ, hσ⟩ := h K n hn
  have hσ' : WhittakerL1BoundAt K n σ := hσ
  have S1 : ∀ x b c d, IsSharpGaugeLimit true σ' x → IsPureWithGoodArchFactor false τ b → IsPureWithGoodArchFactor true σ' c → IsPureWithGoodArchFactor false τ d → LL C μ D κ Φ₁ Φ₂ x b c d = 0 :=
    fun x b c d hx hb hc hd => functional_eq_zero_of_apx_of_pureG (L := fun x => LL C μ D κ Φ₁ Φ₂ x b c d)
      (ll1 hσ' hμ hD C hκ s₁ s₂ (pure_sc hb) (pure_sc hc) (pure_sc hd))
      (cc1 hσ' hμ hD C hκ s₁ s₂ (pure_sc hb) (pure_sc hc) (pure_sc hd))
      (fun y hy => fourVectorIdentity_iff_eq_zero.1 (hQ y b c d hy hb hc hd)) hx
  have S2 : ∀ x b c d, IsSharpGaugeLimit true σ' x → IsSharpGaugeLimit false τ b → IsPureWithGoodArchFactor true σ' c → IsPureWithGoodArchFactor false τ d → LL C μ D κ Φ₁ Φ₂ x b c d = 0 :=
    fun x b c d hx hb hc hd => functional_eq_zero_of_apx_of_pureG (L := fun b => LL C μ D κ Φ₁ Φ₂ x b c d)
      (ll2 hσ' hμ hD C hκ s₁ s₂ hx.1 (pure_sc hc) (pure_sc hd))
      (cc2 hσ' hμ hD C hκ s₁ s₂ hx.1 (pure_sc hc) (pure_sc hd))
      (fun y hy => S1 x y c d hx hy hc hd) hb
  have S3 : ∀ x b c d, IsSharpGaugeLimit true σ' x → IsSharpGaugeLimit false τ b → IsSharpGaugeLimit true σ' c → IsPureWithGoodArchFactor false τ d → LL C μ D κ Φ₁ Φ₂ x b c d = 0 :=
    fun x b c d hx hb hc hd => functional_eq_zero_of_apx_of_pureG (L := fun c => LL C μ D κ Φ₁ Φ₂ x b c d)
      (ll3 hσ' hμ hD C hκ s₁ s₂ hx.1 hb.1 (pure_sc hd))
      (cc3 hσ' hμ hD C hκ s₁ s₂ hx.1 hb.1 (pure_sc hd))
      (fun y hy => S2 x b y d hx hb hy hd) hc
  exact fourVectorIdentity_iff_eq_zero.2 (functional_eq_zero_of_apx_of_pureG (L := fun d => LL C μ D κ Φ₁ Φ₂ φ₁ φ₁' φ₂ d)
    (ll4 hσ' hμ hD C hκ s₁ s₂ a₁.1 a₁'.1 a₂.1)
    (cc4 hσ' hμ hD C hκ s₁ s₂ a₁.1 a₁'.1 a₂.1)
    (fun y hy => S3 φ₁ φ₁' φ₂ y a₁ a₁' a₂ hy) a₂')
end TermwiseIntegrationLemmas
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate Pointwise
open RankinSelbergTheory (G GF RightDerivativesBounded₂ Fix IsSmoothBoundedCuspidal PartialWhittakerCoefficient iT)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace KernelTestFunction
theorem ms {α : Type} [MeasurableSpace α] {ν : Measure α} {f : α → ℂ} (h : MemLp (star f) 2 ν) : MemLp f 2 ν := by
  have := h.star
  rwa [star_star] at this
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
theorem integral_fundamentalDomain_mul_right₂ (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (t : H) :
    ∫ y in D, f (y * t) ∂μ = ∫ y in D, f y ∂μ := by
  have h1 : IsFundamentalDomain Γ (MulOpposite.op t • D) μ := hD.smul_of_comm (MulOpposite.op t)
  have e : (fun y => y * t) ⁻¹' (MulOpposite.op t • D) = D := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  have h2 := (measurePreserving_mul_right μ t).setIntegral_preimage_emb (measurableEmbedding_mulRight t) f (MulOpposite.op t • D)
  rw [e] at h2
  rw [h2]
  exact h1.setIntegral_eq hD fun γ x => hf γ.1 γ.2 x
theorem zero_of_null (hD : IsFundamentalDomain Γ D μ) {d : H → ℂ} (hc : Continuous d) (hi : ∀ γ ∈ Γ, ∀ g, d (γ * g) = d g)
    (h : ∀ᵐ y ∂μ.restrict D, d y = 0) : d = 0 := by
  have hS : IsOpen {y | d y ≠ 0} := isOpen_ne_fun hc continuous_const
  have h0 : μ ({y | d y ≠ 0} ∩ D) = 0 := by
    have := (ae_iff.1 h)
    rwa [Measure.restrict_apply hS.measurableSet] at this
  have h1 : μ {y | d y ≠ 0} = 0 := hD.measure_zero_of_invariant _ (fun γ => by
    ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, Subgroup.smul_def, smul_eq_mul]
    have := hi _ (γ⁻¹).2 y
    simpa using congrArg (· ≠ 0) this) (by rwa [Set.inter_comm] at h0 ⊢ )
  have h2 := (hS.measure_eq_zero_iff μ).1 h1
  funext y
  by_contra e
  exact (Set.eq_empty_iff_forall_notMem.1 h2 y) e
theorem ker_unique (hσ : SymplecticTransfer.ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) {f f' : H → ℂ} (hf : star f ∈ σ) (hf' : star f' ∈ σ)
    (h : ∀ φ ∈ σ, ∫ y in D, f y * φ y ∂μ = ∫ y in D, f' y * φ y ∂μ) : f = f' := by
  have m1 : MemLp (star f) 2 (μ.restrict D) := (hσ.1 hf).2.2.1
  have m2 : MemLp (star f') 2 (μ.restrict D) := (hσ.1 hf').2.2.1
  have n1 : MemLp f 2 (μ.restrict D) := by simpa using m1.star
  have n2 : MemLp f' 2 (μ.restrict D) := by simpa using m2.star
  have hd : star f - star f' ∈ σ := σ.sub_mem hf hf'
  have md : MemLp (star f - star f') 2 (μ.restrict D) := m1.sub m2
  have i1 : Integrable (fun y => f y * (star f - star f') y) (μ.restrict D) := n1.integrable_mul md
  have i2 : Integrable (fun y => f' y * (star f - star f') y) (μ.restrict D) := n2.integrable_mul md
  have e := h _ hd
  have e2 : ∫ y in D, ((‖(star f - star f') y‖ ^ 2 : ℝ) : ℂ) ∂μ = 0 := by
    have : ∀ y, ((‖(star f - star f') y‖ ^ 2 : ℝ) : ℂ) = f y * (star f - star f') y - f' y * (star f - star f') y := fun y => by
      rw [← sub_mul]
      have : f y - f' y = conj ((star f - star f') y) := by simp [Pi.sub_apply]
      rw [this, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [integral_sub i1 i2, e, sub_self]
  rw [integral_complex_ofReal] at e2
  have e3 := Complex.ofReal_eq_zero.1 e2
  have i3 : Integrable (fun y => ‖(star f - star f') y‖ ^ 2) (μ.restrict D) := md.integrable_norm_pow two_ne_zero
  have e4 := (integral_eq_zero_iff_of_nonneg (fun y => by positivity) i3).1 e3
  have c0 := zero_of_null hD (d := star f - star f') (hσ.1 hd).1 (hσ.1 hd).2.1 (e4.mono fun y hy => by simpa using hy)
  have : star f = star f' := sub_eq_zero.1 c0
  exact star_injective this
end gen
section wk
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ}
theorem whittakerCoeff_add_of_bounded (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {f₁ f₂ : G K n → ℂ} (c₁ : Continuous f₁) (c₂ : Continuous f₂) {B₁ B₂ : ℝ}
    (b₁ : ∀ x, ‖f₁ x‖ ≤ B₁) (b₂ : ∀ x, ‖f₂ x‖ ≤ B₂) (g : G K n) :
    PartialWhittakerCoefficient χ 1 (fun x => f₁ x + f₂ x) g = PartialWhittakerCoefficient χ 1 f₁ g + PartialWhittakerCoefficient χ 1 f₂ g := by
  have := TermwiseIntegrationLemmas.hasSum_whittakerCoeff (ι := Bool) hχ (h := fun i => if i then f₁ else f₂) (f := fun x => f₁ x + f₂ x)
    (c := fun i => if i then B₁ else B₂) (fun i => by cases i <;> simpa) (fun i x => by cases i <;> simp [b₁, b₂])
    (hasSum_fintype _).summable (fun x => by
      convert hasSum_fintype (fun i : Bool => (if i then f₁ else f₂) x) using 1
      simp) g
  have e := this.unique (hasSum_fintype _)
  simpa using e
variable {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ}
theorem ex_bd (h : IsKernelExpansion k φ ψ) : ∃ a b : ι → ℝ, (∀ i x, ‖φ i x‖ ≤ a i) ∧ (∀ i x, ‖ψ i x‖ ≤ b i) ∧ Summable fun i => a i * b i := by
  obtain ⟨-, -, hS, -⟩ := h
  obtain ⟨a, b, h1, h2, h3⟩ := hS 0
  have p : ∀ i x, ‖φ i x‖ ≤ a i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (h1 i).1 x
  have q : ∀ i x, ‖ψ i x‖ ≤ b i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (h1 i).2 x
  refine ⟨a, b, p, q, Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (h2.add h3)⟩
  · exact mul_nonneg ((norm_nonneg _).trans (p i 1)) ((norm_nonneg _).trans (q i 1))
  · nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i), sq_nonneg (b i), (norm_nonneg _).trans (p i 1), (norm_nonneg _).trans (q i 1)]
theorem ex_good (h : IsKernelExpansion k φ ψ) : ∃ B : ℝ, (∀ x y, ‖k x y‖ ≤ B) ∧ (∀ x, Continuous (k x)) ∧
    ∀ χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ → ∀ y, Continuous fun x => PartialWhittakerCoefficient χ 1 (fun y' => k x (iT y')) y := by
  obtain ⟨a, b, p, q, s⟩ := ex_bd h
  obtain ⟨cι, ⟨U, oU, hU⟩, -, hH⟩ := h
  have nb : ∀ i x y, ‖φ i x * conj (ψ i y)‖ ≤ a i * b i := fun i x y => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (p i x) (q i y) (norm_nonneg _) ((norm_nonneg _).trans (p i 1))
  refine ⟨∑' i, a i * b i, fun x y => (hH x y).norm_le_of_bounded s.hasSum (fun i => nb i x y), fun x => ?_, fun χ hχ y => ?_⟩
  · have : k x = fun y => ∑' i, φ i x * conj (ψ i y) := funext fun y => (hH x y).tsum_eq.symm
    rw [this]
    exact continuous_tsum (fun i => continuous_const.mul (Complex.continuous_conj.comp (hU i).2.1.cont)) s fun i y => nb i x y
  · have hs : ∀ x, HasSum (fun i => φ i x * PartialWhittakerCoefficient χ 1 (fun y' => conj (ψ i (iT y'))) y) (PartialWhittakerCoefficient χ 1 (fun y' => k x (iT y')) y) := fun x => by
      have := TermwiseIntegrationLemmas.hasSum_whittakerCoeff hχ (h := fun i y' => φ i x * conj (ψ i (iT y'))) (f := fun y' => k x (iT y')) (c := fun i => a i * b i)
        (fun i => continuous_const.mul (Complex.continuous_conj.comp ((hU i).2.1.cont.comp RankinSelbergTheory.continuous_adelicInvTranspose))) (fun i y' => nb i x _) s
        (fun y' => hH x _) y
      simpa only [TermwiseIntegrationLemmas.whittakerCoeff_const_mul] using this
    have : (fun x => PartialWhittakerCoefficient χ 1 (fun y' => k x (iT y')) y) = fun x => ∑' i, φ i x * PartialWhittakerCoefficient χ 1 (fun y' => conj (ψ i (iT y'))) y :=
      funext fun x => (hs x).tsum_eq.symm
    rw [this]
    refine continuous_tsum (fun i => (hU i).1.cont.mul continuous_const) s fun i x => ?_
    rw [norm_mul]
    exact mul_le_mul (p i x) (TermwiseIntegrationLemmas.norm_whittakerCoeff_le hχ (fun y' => by rw [RCLike.norm_conj]; exact q i _) y) (norm_nonneg _) ((norm_nonneg _).trans (p i 1))
theorem doubleWhittakerCoefficient_add (b : Bool) {k₁ k₂ : G K n → G K n → ℂ} (h₁ : ExK k₁) (h₂ : ExK k₂) (z y : G K n) :
    WW b (fun x y => k₁ x y + k₂ x y) z y = WW b k₁ z y + WW b k₂ z y := by
  obtain ⟨_, _, _, e₁⟩ := h₁
  obtain ⟨_, _, _, e₂⟩ := h₂
  obtain ⟨B₁, u₁, c₁, d₁⟩ := ex_good e₁
  obtain ⟨B₂, u₂, c₂, d₂⟩ := ex_good e₂
  have hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter (RankinSelbergTheory.χb K b) := RankinSelbergTheory.L2.ps_χb b
  have inner : ∀ x, PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 (fun y' => k₁ x (iT y') + k₂ x (iT y')) y =
      PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 (fun y' => k₁ x (iT y')) y + PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 (fun y' => k₂ x (iT y')) y := fun x =>
    whittakerCoeff_add_of_bounded hχ ((c₁ x).comp RankinSelbergTheory.continuous_adelicInvTranspose) ((c₂ x).comp RankinSelbergTheory.continuous_adelicInvTranspose) (fun _ => u₁ x _) (fun _ => u₂ x _) y
  simp only [WW, inner]
  exact whittakerCoeff_add_of_bounded hχ (d₁ _ hχ y) (d₂ _ hχ y) (fun x => TermwiseIntegrationLemmas.norm_whittakerCoeff_le hχ (fun _ => u₁ x _) y) (fun x => TermwiseIntegrationLemmas.norm_whittakerCoeff_le hχ (fun _ => u₂ x _) y) z
theorem doubleWhittakerCoefficient_const_mul (b : Bool) (c : ℂ) (k : G K n → G K n → ℂ) (z y : G K n) : WW b (fun x y => c * k x y) z y = c * WW b k z y := by
  simp only [WW, TermwiseIntegrationLemmas.whittakerCoeff_const_mul]
end wk
end KernelTestFunction
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace FibreRegrouping
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ex_sub {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (P : ι → Prop) :
    IsKernelExpansion (fun x y => ∑' i : {i // P i}, φ i.1 x * conj (ψ i.1 y)) (fun i : {i // P i} => φ i.1) (fun i => ψ i.1) := by
  obtain ⟨c, ⟨U, hU, hf⟩, hs, hk⟩ := h
  refine ⟨inferInstance, ⟨U, hU, fun i => hf i.1⟩, fun m => ?_, fun x y => ?_⟩
  · obtain ⟨a, b, h, ha, hb⟩ := hs m
    exact ⟨fun i => a i.1, fun i => b i.1, fun i => h i.1, ha.comp_injective Subtype.val_injective,
      hb.comp_injective Subtype.val_injective⟩
  · exact ((hk x y).summable.comp_injective Subtype.val_injective).hasSum
theorem isKernelExpansion_swap₂ {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) :
    IsKernelExpansion (swapKernel₂ k) (fun i => star (ψ i)) (fun i => star (φ i)) := by
  obtain ⟨c, ⟨U, hU, hf⟩, hs, hk⟩ := h
  refine ⟨c, ⟨U, hU, fun i => ⟨RankinSelbergTheory.L2.sc_star (hf i).2.1, RankinSelbergTheory.L2.sc_star (hf i).1, TermwiseIntegrationLemmas.fix_star (hf i).2.2.2,
    TermwiseIntegrationLemmas.fix_star (hf i).2.2.1⟩⟩, fun m => ?_, fun x y => ?_⟩
  · obtain ⟨a, b, h, ha, hb⟩ := hs m
    exact ⟨b, a, fun i => ⟨TermwiseIntegrationLemmas.seminormBound_star (h i).2, TermwiseIntegrationLemmas.seminormBound_star (h i).1⟩, hb, ha⟩
  · show HasSum _ (k y x)
    convert hk y x using 2 with i
    simp only [Pi.star_apply, starRingEnd_apply, star_star]
    exact mul_comm _ _
theorem transposeInverse_star_eq_star (ψ : G K n → ℂ) : ti (st ψ) = star ψ := RankinSelbergTheory.EqualRankIntegral.comp_inverseTranspose_involutive _
theorem st_star (φ : G K n → ℂ) : st (star φ) = ti φ := by simp only [st, star_star]
theorem set0 (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) : ∃ D, IsHaarFundamentalDomainSetting 1 μ D := by
  obtain ⟨⟨D, hD⟩, -⟩ := (SimpleTraceFormula.soft K n).fd hn 1 one_pos μ hμ
  exact ⟨D, hn, one_pos, hμ, hD⟩
variable {T : Top K n}
theorem A_eq (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) {v : Pl K} (hv : v ∈ T.S') (j : GLv (Fin n) v) (c : ℂ)
    (he : ∀ (b : Fin (d.m v)) g, d.p v b i (g * j) = c * d.p v b i g) (g : GF K n) :
    d.A a i (g * (finitePlaceEmbeddingGL v j).2) = c * d.A a i g := by
  have e1 : ∀ w, w ≠ v → cp w (g * (finitePlaceEmbeddingGL v j).2) = cp w g := fun w h => by
    rw [map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h, mul_one]
  have e2 : cp v (g * (finitePlaceEmbeddingGL v j).2) = cp v g * j := by rw [map_mul, AutomorphicRepresentationsGL.Loc.cp_jF_snd]
  have e3 : (∀ w ∉ T.S', cp w (g * (finitePlaceEmbeddingGL v j).2) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ↔ ∀ w ∉ T.S', cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
    forall₂_congr fun w hw => by rw [e1 w fun e => hw (e ▸ hv)]
  have e4 : (∏ w : T.S', d.p w.1 (a w) i (cp w.1 (g * (finitePlaceEmbeddingGL v j).2))) = c * ∏ w : T.S', d.p w.1 (a w) i (cp w.1 g) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨v, hv⟩ : T.S')),
      ← Finset.mul_prod_erase Finset.univ (fun w : T.S' => d.p w.1 (a w) i (cp w.1 g)) (Finset.mem_univ (⟨v, hv⟩ : T.S')), ← mul_assoc]
    congr 1
    · show d.p v _ i (cp v (g * (finitePlaceEmbeddingGL v j).2)) = c * d.p v _ i (cp v g)
      rw [e2, he]
    · refine Finset.prod_congr rfl fun w hw => ?_
      rw [e1 w.1 fun e => (Finset.mem_erase.1 hw).1 (Subtype.ext e)]
  simp only [HomogeneousDecomposition.A, e3, e4]
  split_ifs <;> ring
theorem exists_spectral_expansion_kernel (kex : KernelSpectralExpansionStatement) (hn : 0 < n) {μ : Measure (G K n)} {D₀} (s0 : IsHaarFundamentalDomainSetting 1 μ D₀) {ν : Measure (ArchimedeanGL₃ K n)} (hν : ν.IsHaarMeasure)
    {υ α β : ArchimedeanGL₃ K n → ℂ} (h₁ : SimpleTraceFormula.SmI υ) (h₂ : SimpleTraceFormula.SmI α) (h₃ : SimpleTraceFormula.SmI β) {A : GF K n → ℂ} (hA : IsLocallyConstantCompactSupport₂ A) {v : Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType v n)
    (he : ∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * A g) :
    ∃ (ι : Type) (π : ι → Cusp K (Fin n)) (φ ψ : ι → G K n → ℂ), IsKernelExpansion (Kf (tf (hI ν υ α β) A)) φ ψ ∧
      (∀ x, Cen (π x).1 0 ∧ (π x).Unitary ∧ IsSmoothedVector μ (π x) (φ x) ∧ IsSmoothedVector μ (π x) (ψ x) ∧ ∃ v, AutomorphicRepresentationsGL.SCusp ((π x).loc v)) ∧
      ∀ σ, Cen σ.1 0 → IsKernelOn μ D₀ σ (tf (hI ν υ α β) A) fun x y => ∑' i : {i // π i = σ}, φ i.1 x * conj (ψ i.1 y) := by
  obtain ⟨ι, π, φ, ψ, e, p, k⟩ := kex K n hn 1 μ D₀ ν υ α β A v t s0 hν h₁ h₂ h₃ hA he
  have e' : (fun x y => ((1 : ℝ) : ℂ)⁻¹ * Kf (tf (hI ν υ α β) A) x y) = Kf (tf (hI ν υ α β) A) := by
    funext x y; simp
  rw [e'] at e
  exact ⟨ι, π, φ, ψ, e, fun x => ⟨(p x).1, (p x).2.1, (p x).2.2.1, (p x).2.2.2.1, v, (p x).2.2.2.2⟩, k⟩
theorem exists_cuspidal_kernel_expansion (kex : KernelSpectralExpansionStatement) (hn : 0 < n) (d : HomogeneousDecomposition T) (hA : ∀ a i, IsLocallyConstantCompactSupport₂ (d.A a i)) {μ : Measure (G K n)} {D₀} (s0 : IsHaarFundamentalDomainSetting 1 μ D₀)
    (a : d.I) (i : Fin 2) :
    ∃ (ι : Type) (π : ι → Cusp K (Fin n)) (φ ψ : ι → G K n → ℂ), IsKernelExpansion (Kf (d.h a i)) φ ψ ∧
      (∀ x, Cen (π x).1 0 ∧ (π x).Unitary ∧ IsSmoothedVector μ (π x) (φ x) ∧ IsSmoothedVector μ (π x) (ψ x) ∧ ∃ v, AutomorphicRepresentationsGL.SCusp ((π x).loc v)) ∧
      ∀ σ, Cen σ.1 0 → IsKernelOn μ D₀ σ (d.h a i) fun x y => ∑' i : {i // π i = σ}, φ i.1 x * conj (ψ i.1 y) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have e : d.h a 0 = tf (hI T.ν (T.h 4) (T.h 0) (T.h 1)) (d.A a 0) := by rw [HomogeneousDecomposition.h, if_pos rfl]
    rw [e]
    exact exists_spectral_expansion_kernel kex hn s0 T.haar (T.sm _) (T.sm _) (T.sm _) (hA a 0) T.t₂ fun j hj g =>
      A_eq d a 0 T.m₂ j _ (fun b g => d.e₂ b j hj g) g
  · have e : d.h a 1 = tf (hI T.ν (T.h 5) (T.h 2) (T.h 3)) (d.A a 1) := by rw [HomogeneousDecomposition.h, if_neg (by decide)]
    rw [e]
    exact exists_spectral_expansion_kernel kex hn s0 T.haar (T.sm _) (T.sm _) (T.sm _) (hA a 1) T.t₃ fun j hj g =>
      A_eq d a 1 T.m₃ j _ (fun b g => d.e₃ b j hj g) g
end FibreRegrouping
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
namespace FibreRegrouping
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {T : Top K n}
def IsUnitarySupercuspidalSomewhere (π : Cusp K (Fin n)) : Prop := Cen π.1 0 ∧ π.Unitary ∧ ∃ v, AutomorphicRepresentationsGL.SCusp (π.loc v)
def TermwiseIdentityForPair (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) (D : Set (G K n)) (d : HomogeneousDecomposition T) (σ τ : Cusp K (Fin n)) : Prop :=
  ∀ a φ₁ φ₁' φ₂ φ₂', IsSmoothedVector μ σ φ₁ → IsSmoothedVector μ τ φ₁' → IsSmoothedVector μ σ φ₂ → IsSmoothedVector μ τ φ₂' →
    FourVectorIdentity C μ D d.κ φ₁ φ₁' (st φ₂) (st φ₂') (d.HomogeneousVectorTensor a 0) (d.HomogeneousVectorTensor a 1)
def BadP (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) (D D₀ : Set (G K n)) (d : HomogeneousDecomposition T) (σ τ : Cusp K (Fin n)) : Prop :=
  ∀ k₁ k₂ : d.I → G K n → G K n → ℂ, (∀ a, IsKernelOn μ D₀ σ (d.h a 0) (k₁ a) ∧ IsKernelOn μ D₀ τ (d.h a 1) (k₂ a)) →
  (∫ z in D, ∫ y in D, ∑ a, TwoKernelTerm C d.κ (k₁ a) (k₂ a) (d.HomogeneousVectorTensor a 0) (d.HomogeneousVectorTensor a 1) z y ∂μ ∂μ) = 0 ∧
  (∫ z in D, ∫ y in D, ∑ a, TwoKernelTerm C.dual (fun x => d.κ (-x)) (swapKernel₂ (k₁ a)) (swapKernel₂ (k₂ a)) (FT (d.HomogeneousVectorTensor a 1)) (FT (d.HomogeneousVectorTensor a 0)) z y ∂μ ∂μ) = 0
theorem integral_eq_integral_dualTestFunction (tok : SumThroughKernels) (kex : KernelSpectralExpansionStatement) (expd : TermwiseIntegration) (hn : 0 < n) (C : UnitaryIdeleCharacterPair K) (d : HomogeneousDecomposition T) {μ : Measure (G K n)} {D D₀ : Set (G K n)}
    [SFinite (μ.restrict D)] (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (s0 : IsHaarFundamentalDomainSetting 1 μ D₀)
    (hp : ∀ σ τ, IsUnitarySupercuspidalSomewhere σ → IsUnitarySupercuspidalSomewhere τ → TermwiseIdentityForPair C μ D d σ τ ∨ BadP C μ D D₀ d σ τ) :
    Integrable (fun p : G K n × G K n => TOi C T.f p.1 p.2) ((μ.restrict D).prod (μ.restrict D)) ∧
    Integrable (fun p : G K n × G K n => TOi C.dual (DualTestFunction T.f) p.1 p.2) ((μ.restrict D).prod (μ.restrict D)) ∧
    ∫ z in D, ∫ y in D, TOi C T.f z y ∂μ ∂μ = ∫ z in D, ∫ y in D, TOi C.dual (DualTestFunction T.f) z y ∂μ ∂μ := by
  obtain ⟨κ0, hb, ht⟩ := tok K n hn T d
  have κ1 := TermwiseIntegrationLemmas.kap_neg κ0
  have r0 : ∀ a i, Rap (d.HomogeneousVectorTensor a i) := fun a i => (hb a i).2.2.1
  have r1 : ∀ a i, Rap (FT (d.HomogeneousVectorTensor a i)) := fun a i => (hb a i).2.2.2
  choose ι π φ ψ hE hP hK using fun a i => exists_cuspidal_kernel_expansion kex hn d (fun a i => (hb a i).2.1) s0 a i
  have E := fun a => expd K n hn C μ D d.κ _ _ _ _ _ _ _ _ _ _ hμ hD κ0 (hE a 0) (hE a 1) (r0 a 0) (r0 a 1)
  have E' := fun a => expd K n hn C.dual μ D (fun x => d.κ (-x)) _ _ _ _ _ _ _ _ _ _ hμ hD κ1 (isKernelExpansion_swap₂ (hE a 0)) (isKernelExpansion_swap₂ (hE a 1))
    (r1 a 1) (r1 a 0)
  have e1 : ∀ z y, TOi C T.f z y = ∑ a, TwoKernelTerm C d.κ (Kf (d.h a 0)) (Kf (d.h a 1)) (d.HomogeneousVectorTensor a 0) (d.HomogeneousVectorTensor a 1) z y := fun z y => (ht C z y).1
  have e2 : ∀ z y, TOi C.dual (DualTestFunction T.f) z y = ∑ a, TwoKernelTerm C.dual (fun x => d.κ (-x)) (swapKernel₂ (Kf (d.h a 0))) (swapKernel₂ (Kf (d.h a 1)))
    (FT (d.HomogeneousVectorTensor a 1)) (FT (d.HomogeneousVectorTensor a 0)) z y := fun z y => (ht C.dual z y).2
  refine ⟨?_, ?_, ?_⟩
  · simp only [e1]; exact integrable_finsetSum _ fun a _ => (E a).1
  · simp only [e2]; exact integrable_finsetSum _ fun a _ => (E' a).1
  simp only [e1, e2]
  rw [iter_sum _ _ _ fun a => (E a).1, iter_sum _ _ _ fun a => (E' a).1]
  refine regroup (fun a => π a 0) (fun a => π a 1)
    (fun a x => Lam C μ D d.κ (φ a 0 x.1) (φ a 1 x.2) (st (ψ a 0 x.1)) (st (ψ a 1 x.2)) (d.HomogeneousVectorTensor a 0) (d.HomogeneousVectorTensor a 1))
    (fun a x => Lam C.dual μ D (fun x => d.κ (-x)) (star (ψ a 0 x.1)) (star (ψ a 1 x.2)) (st (star (φ a 0 x.1))) (st (star (φ a 1 x.2)))
      (FT (d.HomogeneousVectorTensor a 1)) (FT (d.HomogeneousVectorTensor a 0))) _ _ (fun a => (E a).2) (fun a => (E' a).2) fun σ τ => ?_
  by_cases ne : ∃ a, Nonempty ({i // π a 0 i = σ} × {j // π a 1 j = τ})
  swap
  · refine Finset.sum_congr rfl fun a _ => ?_
    have : IsEmpty ({i // π a 0 i = σ} × {j // π a 1 j = τ}) := not_nonempty_iff.1 fun h => ne ⟨a, h⟩
    rw [tsum_empty, tsum_empty]
  obtain ⟨a₀, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩ := ne
  have pσ : IsUnitarySupercuspidalSomewhere σ := hi ▸ ⟨(hP a₀ 0 i).1, (hP a₀ 0 i).2.1, (hP a₀ 0 i).2.2.2.2⟩
  have pτ : IsUnitarySupercuspidalSomewhere τ := hj ▸ ⟨(hP a₀ 1 j).1, (hP a₀ 1 j).2.1, (hP a₀ 1 j).2.2.2.2⟩
  rcases hp σ τ pσ pτ with g | b
  · refine Finset.sum_congr rfl fun a _ => tsum_congr fun x => ?_
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := x
    have := g a (φ a 0 i) (φ a 1 j) (ψ a 0 i) (ψ a 1 j) (hi ▸ (hP a 0 i).2.2.1) (hj ▸ (hP a 1 j).2.2.1)
      (hi ▸ (hP a 0 i).2.2.2.1) (hj ▸ (hP a 1 j).2.2.2.1)
    unfold FourVectorIdentity at this
    rw [transposeInverse_star_eq_star, transposeInverse_star_eq_star] at this
    simp only [st_star]
    exact this
  · obtain ⟨z1, z2⟩ := b (fun a x y => ∑' i : {i // π a 0 i = σ}, φ a 0 i.1 x * conj (ψ a 0 i.1 y))
      (fun a x y => ∑' i : {i // π a 1 i = τ}, φ a 1 i.1 x * conj (ψ a 1 i.1 y)) fun a => ⟨hK a 0 σ pσ.1, hK a 1 τ pτ.1⟩
    have F := fun a => expd K n hn C μ D d.κ _ _ _ _ _ _ _ _ _ _ hμ hD κ0 (ex_sub (hE a 0) fun i => π a 0 i = σ)
      (ex_sub (hE a 1) fun i => π a 1 i = τ) (r0 a 0) (r0 a 1)
    have F' := fun a => expd K n hn C.dual μ D (fun x => d.κ (-x)) _ _ _ _ _ _ _ _ _ _ hμ hD κ1
      (isKernelExpansion_swap₂ (ex_sub (hE a 0) fun i => π a 0 i = σ)) (isKernelExpansion_swap₂ (ex_sub (hE a 1) fun i => π a 1 i = τ)) (r1 a 1) (r1 a 0)
    rw [iter_sum _ _ _ fun a => (F a).1] at z1
    rw [iter_sum _ _ _ fun a => (F' a).1] at z2
    refine Eq.trans ?_ (z1.trans (z2.symm.trans ?_))
    · exact Finset.sum_congr rfl fun a _ => (F a).2.tsum_eq
    · exact Finset.sum_congr rfl fun a _ => (F' a).2.tsum_eq.symm
end FibreRegrouping
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open RankinSelbergTheory (FT)
open FibreRegrouping
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem spec_of (hom : HomogeneousReduction) (tok : SumThroughKernels) (kex : KernelSpectralExpansionStatement) (expd : TermwiseIntegration) (apx : SharpGaugeDensity) (lim : SpectralPassageToLimit) (tmp : ExponentsAndTemperedness) (quad : GoodPairsStatement) (bad : OtherPairsVanish) :
    CyclicBaseChange.E.SpectralSidesAgree₂ := by
  intro k _ _ hB D n T μ E h2 hS h₂ h₃ hM hu hμ hE
  obtain ⟨u, huT, huS, hu2, hu3, m1, m2⟩ := hu
  have hn : 0 < n := by omega
  obtain ⟨tz, tt⟩ := tmp k hB
  obtain ⟨z, hz⟩ := tz D
  obtain ⟨m, T', hT, hsum⟩ := hom k n hn T
  obtain ⟨D₀, s0⟩ := set0 hn hμ
  have := (SimpleTraceFormula.soft k n).lgA
  have := hμ
  have key : ∀ b, Integrable (fun p : RankinSelbergTheory.G k n × RankinSelbergTheory.G k n => TOi D.C (T' b).f p.1 p.2) ((μ.restrict E).prod (μ.restrict E)) ∧
      Integrable (fun p : RankinSelbergTheory.G k n × RankinSelbergTheory.G k n => TOi D.C.dual (DualTestFunction (T' b).f) p.1 p.2) ((μ.restrict E).prod (μ.restrict E)) ∧
      ∫ z in E, ∫ y in E, TOi D.C (T' b).f z y ∂μ ∂μ = ∫ z in E, ∫ y in E, TOi D.C.dual (DualTestFunction (T' b).f) z y ∂μ ∂μ := fun b => by
    obtain ⟨⟨d⟩, hS', h2', h3', hMono⟩ := hT b
    obtain ⟨κ0, hb, -⟩ := tok k n hn (T' b) d
    refine integral_eq_integral_dualTestFunction tok kex expd hn D.C d hμ hE s0 fun σ τ pσ pτ => ?_
    obtain ⟨vσ, sσ⟩ := pσ.2.2
    obtain ⟨vτ, sτ⟩ := pτ.2.2
    have tσ : Tm σ hn := tt n hn σ vσ pσ.2.1 pσ.1 sσ
    have tτ : Tm τ hn := tt n hn τ vτ pτ.2.1 pτ.1 sτ
    by_cases ok : Ok D z u σ τ
    · left
      intro a φ₁ φ₁' φ₂ φ₂' q1 q2 q3 q4
      exact lim k n hn D.C μ E d.κ σ τ _ _ hμ hE κ0 (hb a 0).2.2 (hb a 1).2.2
        (fun ψ₁ ψ₁' ψ₂ ψ₂' p1 p2 p3 p4 => quad k hB D z u n hn σ τ μ E d.κ ((T' b).P 0) ((T' b).P 1) _ _ hz huS tσ tτ ok hμ hE κ0
          (hb a 0).1 (hb a 1).1 ψ₁ ψ₁' ψ₂ ψ₂' p1 p2 p3 p4) φ₁ φ₁' (st φ₂) (st φ₂')
        (apx k n hn inferInstance μ σ true φ₁ hμ pσ.1 pσ.2.1 tσ.2.2.1 q1).1
        (apx k n hn inferInstance μ τ false φ₁' hμ pτ.1 pτ.2.1 tτ.2.2.1 q2).1
        (apx k n hn inferInstance μ σ true φ₂ hμ pσ.1 pσ.2.1 tσ.2.2.1 q3).2
        (apx k n hn inferInstance μ τ false φ₂' hμ pτ.1 pτ.2.1 tτ.2.2.1 q4).2
    · right
      intro k₁ k₂ hk
      unfold Ok at ok
      push Not at ok
      obtain ⟨v, hv, hg⟩ := ok
      have hvP : v ∈ T.S' ∧ v ≠ T.v₂ ∧ v ≠ T.v₃ ∧ Mono D.C (T.F v) ∧ Mono D.C.dual (Fdv (T.F v)) := by
        rcases Finset.mem_insert.1 hv with rfl | h
        · exact ⟨huT, hu2, hu3, m1, m2⟩
        · exact ⟨hS h, fun e => h₂ (e ▸ h), fun e => h₃ (e ▸ h), (hM v h).1, (hM v h).2⟩
      obtain ⟨vT, v2, v3, n1, n2⟩ := hvP
      exact bad k n hn D.C (T' b) d 1 μ D₀ E σ τ v (z 0 v) (z 1 v) k₁ k₂ s0 hE pσ.2.1 pτ.2.1 pσ.1 pτ.1 (hS' ▸ vT) (h2' ▸ v2) (h3' ▸ v3)
        (fun x => ⟨(hz.1.2.2 v).2 x, (hz.2.2.2 v).2 x⟩) ((hMono D.C v vT).1 n1) ((hMono D.C.dual v vT).2 n2) hg hk
  have e1 : ∀ z y, TOi D.C T.f z y = ∑ b, TOi D.C (T' b).f z y := fun z y => (hsum D.C z y).1
  have e2 : ∀ z y, TOi D.C.dual (DualTestFunction T.f) z y = ∑ b, TOi D.C.dual (DualTestFunction (T' b).f) z y := fun z y => (hsum D.C.dual z y).2
  show ∫ z in E, ∫ y in E, TOi D.C T.f z y ∂μ ∂μ = ∫ z in E, ∫ y in E, TOi D.C.dual (DualTestFunction T.f) z y ∂μ ∂μ
  simp only [e1, e2]
  rw [iter_sum _ _ _ fun b => (key b).1, iter_sum _ _ _ fun b => (key b).2.1]
  exact Finset.sum_congr rfl fun b _ => (key b).2.2
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.E.S
namespace KernelFolding
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap ΓR IsAdelicUnipotentInvariant)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open TermwiseIntegrationLemmas UnipotentFoldingMellin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem continuous_whittakerCoeff (b : Bool) {φ : G K n → ℂ} (h : Continuous φ) : Continuous (PartialWhittakerCoefficient (χb K b) 1 φ) :=
  RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient (RankinSelbergTheory.L2.ps_χb b) h 1
theorem ex_sc {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (i : ι) : IsSmoothBoundedCuspidal (φ i) ∧ IsSmoothBoundedCuspidal (st (ψ i)) := by
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  exact ⟨(hU i).1, sc_st (hU i).2.1⟩
theorem exists_summable_whittakerCoeff_mul_bound {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (b : Bool) (h : IsKernelExpansion k φ ψ) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ i z y, ‖PartialWhittakerCoefficient (χb K b) 1 (φ i) z * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y‖ ≤ u i := by
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  obtain ⟨a, c, hab, sa, sb⟩ := hm 0
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) b
  have na : ∀ i x, ‖φ i x‖ ≤ a i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).1 x
  have nb : ∀ i x, ‖ψ i x‖ ≤ c i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).2 x
  have ns : ∀ i x, ‖st (ψ i) x‖ ≤ c i := fun i x => by rw [st_apply, RCLike.norm_conj]; exact nb i _
  have a0 : ∀ i, 0 ≤ a i := fun i => (norm_nonneg _).trans (na i 1)
  have b0 : ∀ i, 0 ≤ c i := fun i => (norm_nonneg _).trans (nb i 1)
  refine ⟨fun i => a i * c i, sum_ab a0 b0 sa sb, fun i z y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (norm_whittakerCoeff_le hχ (na i) z) (norm_whittakerCoeff_le hχ (ns i) y) (norm_nonneg _) (a0 i)
theorem summable_and_hasSum_doubleWhittakerCoefficient {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (b : Bool) (h : IsKernelExpansion k φ ψ) (z y : G K n) :
    (Summable fun i => ‖PartialWhittakerCoefficient (χb K b) 1 (φ i) z * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y‖) ∧
    HasSum (fun i => PartialWhittakerCoefficient (χb K b) 1 (φ i) z * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y) (WW b k z y) := by
  obtain ⟨u, us, ub⟩ := exists_summable_whittakerCoeff_mul_bound b h
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  have := hc
  obtain ⟨a, c, hab, sa, sb⟩ := hm 0
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) b
  have na : ∀ i x, ‖φ i x‖ ≤ a i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).1 x
  have nb : ∀ i x, ‖ψ i x‖ ≤ c i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).2 x
  have ns : ∀ i x, ‖st (ψ i) x‖ ≤ c i := fun i x => by rw [st_apply, RCLike.norm_conj]; exact nb i _
  have a0 : ∀ i, 0 ≤ a i := fun i => (norm_nonneg _).trans (na i 1)
  have b0 : ∀ i, 0 ≤ c i := fun i => (norm_nonneg _).trans (nb i 1)
  have sab := sum_ab a0 b0 sa sb
  have cs : ∀ i, Continuous (st (ψ i)) := fun i => (sc_st (hU i).2.1).cont
  have cφ : ∀ i, Continuous (φ i) := fun i => (hU i).1.cont
  have nw : ∀ i, ‖PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y‖ ≤ c i := fun i => norm_whittakerCoeff_le hχ (ns i) y
  have s1 : ∀ x, HasSum (fun i => φ i x * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y) (PartialWhittakerCoefficient (χb K b) 1 (fun y' => k x (iT y')) y) := fun x => by
    have := hasSum_whittakerCoeff hχ (h := fun i y' => φ i x * st (ψ i) y') (f := fun y' => k x (iT y')) (c := fun i => a i * c i)
      (fun i => continuous_const.mul (cs i))
      (fun i y' => by rw [norm_mul]; exact mul_le_mul (na i x) (ns i y') (norm_nonneg _) (a0 i))
      sab (fun y' => hsum x (iT y')) y
    simpa only [whittakerCoeff_const_mul] using this
  have s2 := hasSum_whittakerCoeff hχ (h := fun i x => φ i x * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y)
    (f := fun x => PartialWhittakerCoefficient (χb K b) 1 (fun y' => k x (iT y')) y) (c := fun i => a i * c i)
    (fun i => (cφ i).mul continuous_const)
    (fun i x => by rw [norm_mul]; exact mul_le_mul (na i x) (nw i) (norm_nonneg _) (a0 i)) sab s1 z
  simp only [whittakerCoeff_mul_const] at s2
  exact ⟨Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ub i z y) us, s2⟩
theorem continuous_doubleWhittakerCoefficient {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (b : Bool) (h : IsKernelExpansion k φ ψ) :
    Continuous fun p : G K n × G K n => WW b k p.1 p.2 := by
  obtain ⟨u, us, ub⟩ := exists_summable_whittakerCoeff_mul_bound b h
  have e : (fun p : G K n × G K n => WW b k p.1 p.2) =
      fun p => ∑' i, PartialWhittakerCoefficient (χb K b) 1 (φ i) p.1 * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) p.2 :=
    funext fun p => (summable_and_hasSum_doubleWhittakerCoefficient b h p.1 p.2).2.tsum_eq.symm
  rw [e]
  exact continuous_tsum (fun i => ((continuous_whittakerCoeff b (ex_sc h i).1.cont).comp continuous_fst).mul
    ((continuous_whittakerCoeff b (ex_sc h i).2.cont).comp continuous_snd)) us fun i p => ub i p.1 p.2
theorem exists_lift_of_unitriangular {u : G K n} (hu : SymplecticTransfer.UniT (jG u)) : ∃ v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n, v.1 = u ∧ v ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1 := by
  have d : adelicDet u = 1 := by simpa [adelicDet_one] using detA_unitriangular_mul u hu 1
  exact ⟨⟨u, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by rw [d]; exact AutomorphicRepresentationsGL.ideleNorm_one₂)⟩, rfl, RankinSelbergTheory.L2.mem_unipotent_iff_unitriangular₂.2 hu⟩
theorem w_N {φ : G K n → ℂ} (s : IsSmoothBoundedCuspidal φ) (b : Bool) {v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n} (hv : v ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1) (g : G K n) :
    PartialWhittakerCoefficient (χb K b) 1 φ (v.1 * g) = χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v) * PartialWhittakerCoefficient (χb K b) 1 φ g :=
  RankinSelbergTheory.C2.W_V (RankinSelbergTheory.C2.ps_b b) (RankinSelbergTheory.C2.pa_of_au s.toAu) hv g
theorem chi_mul (b : Bool) (x) : χb K b x * χb K (!b) x = 1 := by
  have h := (RankinSelbergTheory.C2.ps_b (F := K) b).nrm x
  have z : χb K b x ≠ 0 := fun e => by simp [e] at h
  rw [RankinSelbergTheory.C2.χb_not, AddChar.inv_apply']
  exact mul_inv_cancel₀ z
theorem doubleWhittakerCoefficient_unipotent_mul_left {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (b : Bool) {v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n}
    (hv : v ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1) (z y : G K n) : WW b k (v.1 * z) y = χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v) * WW b k z y := by
  have A := (summable_and_hasSum_doubleWhittakerCoefficient b h (v.1 * z) y).2
  have B := (summable_and_hasSum_doubleWhittakerCoefficient b h z y).2.mul_left (χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v))
  have e : (fun i => PartialWhittakerCoefficient (χb K b) 1 (φ i) (v.1 * z) * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y) =
      fun i => χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v) * (PartialWhittakerCoefficient (χb K b) 1 (φ i) z * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y) :=
    funext fun i => by rw [w_N (ex_sc h i).1 b hv]; ring
  rw [e] at A
  exact A.unique B
theorem WW_mul_left_of_mem_VV {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (b : Bool) {v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n}
    (hv : v ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1) (z y : G K n) : WW b k z (v.1 * y) = χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v) * WW b k z y := by
  have A := (summable_and_hasSum_doubleWhittakerCoefficient b h z (v.1 * y)).2
  have B := (summable_and_hasSum_doubleWhittakerCoefficient b h z y).2.mul_left (χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v))
  have e : (fun i => PartialWhittakerCoefficient (χb K b) 1 (φ i) z * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) (v.1 * y)) =
      fun i => χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v) * (PartialWhittakerCoefficient (χb K b) 1 (φ i) z * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y) :=
    funext fun i => by rw [w_N (ex_sc h i).2 b hv]; ring
  rw [e] at A
  exact A.unique B
theorem wt_Nz (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) {u : G K n} (hu : SymplecticTransfer.UniT (jG u)) (z y : G K n) : wt C κ (u * z) y = wt C κ z y := by
  simp only [wt]; rw [detA_unitriangular_mul u hu z, RankinSelbergTheory.C2.ad_N u hu z]
theorem weight_unitriangular_mul_right (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) {u : G K n} (hu : SymplecticTransfer.UniT (jG u)) (z y : G K n) : wt C κ z (u * y) = wt C κ z y := by
  simp only [wt]; rw [detA_unitriangular_mul u hu y, RankinSelbergTheory.C2.ad_N u hu y]
section kw
variable {ι₁ ι₂ : Type} {C : UnitaryIdeleCharacterPair K} {κ : ℝ → ℂ} {k₁ k₂ : G K n → G K n → ℂ} {φ₁ ψ₁ : ι₁ → G K n → ℂ} {φ₂ ψ₂ : ι₂ → G K n → ℂ}
    {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ}
theorem foldedKernelIntegrand_unitriangular_mul_left (hn : 0 < n) (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂) (b : Bool) {u : G K n} (hu : SymplecticTransfer.UniT (jG u)) (z y : G K n) :
    FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (u * z, y) = FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (z, y) := by
  obtain ⟨v, rfl, hv⟩ := exists_lift_of_unitriangular hu
  simp only [FoldedKernelIntegrand]
  rw [doubleWhittakerCoefficient_unipotent_mul_left e₁ b hv, doubleWhittakerCoefficient_unipotent_mul_left e₂ (!b) hv, wt_Nz C κ hu, RankinSelbergTheory.C2.lr_N hn _ hu]
  linear_combination (wt C κ z y * WW b k₁ z y * WW (!b) k₂ z y * Φ₁ (lr z) * Φ₂ (lr y)) * chi_mul (K := K) b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v)
theorem KW_mul_left_of_uniT (hn : 0 < n) (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂) (b : Bool) {u : G K n} (hu : SymplecticTransfer.UniT (jG u)) (z y : G K n) :
    FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (z, u * y) = FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (z, y) := by
  obtain ⟨v, rfl, hv⟩ := exists_lift_of_unitriangular hu
  simp only [FoldedKernelIntegrand]
  rw [WW_mul_left_of_mem_VV e₁ b hv, WW_mul_left_of_mem_VV e₂ (!b) hv, weight_unitriangular_mul_right C κ hu, RankinSelbergTheory.C2.lr_N hn _ hu]
  linear_combination (wt C κ z y * WW b k₁ z y * WW (!b) k₂ z y * Φ₁ (lr z) * Φ₂ (lr y)) * chi_mul (K := K) b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v)
theorem continuous_foldedKernelIntegrand (hκ : Kap κ) (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂) (r₁ : Rap Φ₁) (r₂ : Rap Φ₂) (b : Bool) :
    Continuous (FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂) :=
  ((((wt_cont C hκ).mul (continuous_doubleWhittakerCoefficient b e₁)).mul (continuous_doubleWhittakerCoefficient (!b) e₂)).mul ((continuous_rapidDecay_lastRow r₁).comp continuous_fst)).mul
    ((continuous_rapidDecay_lastRow r₂).comp continuous_snd)
theorem w_flip {φ : G K n → ℂ} (s : IsSmoothBoundedCuspidal φ) (c : Bool) (x : G K n) :
    PartialWhittakerCoefficient (χb K c) 1 φ (rationalToAdelicGL₄ K _ (bt K n) * x) = PartialWhittakerCoefficient (χb K (!c)) 1 φ x := by
  have s' := RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose s
  have t : ti (ti φ) = φ := funext fun g => by simp only [ti, RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose]
  have e : (χb K (!c))⁻¹ = χb K c := by cases c <;> simp [χb]
  have B := RankinSelbergTheory.L2.whittakerCoeff_inverseTranspose s'.toAu (RankinSelbergTheory.C2.ps_b (F := K) (!c)) (rationalToAdelicGL₄ K _ (bt K n) * x)
  rw [e, t] at B
  have A := tilde_whittaker_bt_mul s'.toAu (!c) x
  rw [t] at A
  exact B.trans A
theorem doubleWhittakerCoefficient_translate_eq_not (h₁ : IsKernelExpansion k₁ φ₁ ψ₁) (b : Bool) (z y : G K n) :
    WW b k₁ (rationalToAdelicGL₄ K _ (bt K n) * z) (rationalToAdelicGL₄ K _ (bt K n) * y) = WW (!b) k₁ z y := by
  have A := (summable_and_hasSum_doubleWhittakerCoefficient b h₁ (rationalToAdelicGL₄ K _ (bt K n) * z) (rationalToAdelicGL₄ K _ (bt K n) * y)).2
  have e : (fun i => PartialWhittakerCoefficient (χb K b) 1 (φ₁ i) (rationalToAdelicGL₄ K _ (bt K n) * z) * PartialWhittakerCoefficient (χb K b) 1 (st (ψ₁ i)) (rationalToAdelicGL₄ K _ (bt K n) * y)) =
      fun i => PartialWhittakerCoefficient (χb K (!b)) 1 (φ₁ i) z * PartialWhittakerCoefficient (χb K (!b)) 1 (st (ψ₁ i)) y :=
    funext fun i => by rw [w_flip (ex_sc h₁ i).1, w_flip (ex_sc h₁ i).2]
  rw [e] at A
  exact A.unique (summable_and_hasSum_doubleWhittakerCoefficient (!b) h₁ z y).2
theorem wt_flip (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (γ : GL (Fin n) K) (z y : G K n) : wt C κ (rationalToAdelicGL₄ K _ γ * z) (rationalToAdelicGL₄ K _ γ * y) = wt C κ z y := by
  have r := congrArg (fun u : ℂˣ => (u : ℂ)) (C.rat (GeneralLinearGroup.det γ))
  simp only [Units.val_mul, Units.val_one] at r
  simp only [wt, adelicDet_mul, adelicDet_rational, map_mul, Units.val_mul, RankinSelbergTheory.C2.ad_G]
  linear_combination ((C.χ₁ (adelicDet z) : ℂ) * √(ad z) * ((C.χ₂ (adelicDet y) : ℂ) * √(ad y)) * κ (-Real.log (ad z * ad y))) * r
theorem foldedKernelIntegrand_translate_eq_not (hn : 0 < n) (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂) (b : Bool) (z y : G K n) :
    FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (rationalToAdelicGL₄ K _ (bt K n) * z, rationalToAdelicGL₄ K _ (bt K n) * y) = FoldedKernelIntegrand (!b) C κ k₁ k₂ Φ₁ Φ₂ (z, y) := by
  simp only [FoldedKernelIntegrand]
  rw [wt_flip, doubleWhittakerCoefficient_translate_eq_not e₁, doubleWhittakerCoefficient_translate_eq_not e₂, RankinSelbergTheory.C2.lr_P hn _ ⟨bt K n, bt_mem_rowGrp hn, rfl⟩ z, RankinSelbergTheory.C2.lr_P hn _ ⟨bt K n, bt_mem_rowGrp hn, rfl⟩ y]
end kw
end KernelFolding
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.E.S
namespace KernelFolding
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap ΓR IsAdelicUnipotentInvariant)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open TermwiseIntegrationLemmas UnipotentFoldingMellin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def FoldedFourVectorTerm (b : Bool) (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (a a' c c' : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (z y : G K n) : ℂ :=
  wt C κ z y * (PartialWhittakerCoefficient (χb K b) 1 a z * PartialWhittakerCoefficient (χb K (!b)) 1 a' z * Φ₁ (lr z)) * (PartialWhittakerCoefficient (χb K b) 1 c y * PartialWhittakerCoefficient (χb K (!b)) 1 c' y * Φ₂ (lr y))
def WhittakerTermNorm (b : Bool) (σ : ℝ) (φ : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z : G K n) : ℝ :=
  ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ
theorem tw_cont (b : Bool) (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ) {a a' c c' : G K n → ℂ} {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ}
    (ca : Continuous a) (ca' : Continuous a') (cc : Continuous c) (cc' : Continuous c') (r₁ : Rap Φ₁) (r₂ : Rap Φ₂) :
    Continuous fun p : G K n × G K n => FoldedFourVectorTerm b C κ a a' c c' Φ₁ Φ₂ p.1 p.2 :=
  ((wt_cont C hκ).mul (((((continuous_whittakerCoeff b ca).mul (continuous_whittakerCoeff (!b) ca')).mul (continuous_rapidDecay_lastRow r₁))).comp continuous_fst)).mul
    ((((continuous_whittakerCoeff b cc).mul (continuous_whittakerCoeff (!b) cc')).mul (continuous_rapidDecay_lastRow r₂)).comp continuous_snd)
variable {μ : Measure (G K n)} [μ.IsHaarMeasure] {D : Set (G K n)}
theorem tw_core (b : Bool) (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ) {σ c₀ : ℝ} (c0 : 0 ≤ c₀)
    (hw : ∀ z y : G K n, ‖wt C κ z y‖ ≤ c₀ * (ad z ^ σ * ad y ^ σ))
    {a a' c c' : G K n → ℂ} {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} {B₁ B₂ : ℝ}
    (ca : Continuous a) (ca' : Continuous a') (cc : Continuous c) (cc' : Continuous c') (r₁ : Rap Φ₁) (r₂ : Rap Φ₂)
    (b₁ : ∀ g, ‖PartialWhittakerCoefficient (χb K (!b)) 1 a' g‖ ≤ B₁) (b₂ : ∀ g, ‖PartialWhittakerCoefficient (χb K (!b)) 1 c' g‖ ≤ B₂)
    (i₁ : IntegrableOn (WhittakerTermNorm b σ a Φ₁) D μ) (i₂ : IntegrableOn (WhittakerTermNorm b σ c Φ₂) D μ) :
    Integrable (fun p : G K n × G K n => FoldedFourVectorTerm b C κ a a' c c' Φ₁ Φ₂ p.1 p.2) (νD μ D) ∧
    ∫ p, ‖FoldedFourVectorTerm b C κ a a' c c' Φ₁ Φ₂ p.1 p.2‖ ∂(νD μ D) ≤ c₀ * B₁ * B₂ * ((∫ z in D, WhittakerTermNorm b σ a Φ₁ z ∂μ) * ∫ z in D, WhittakerTermNorm b σ c Φ₂ z ∂μ) := by
  have B10 : 0 ≤ B₁ := (norm_nonneg _).trans (b₁ 1)
  have B20 : 0 ≤ B₂ := (norm_nonneg _).trans (b₂ 1)
  have dom : Integrable (fun p : G K n × G K n => (c₀ * B₁ * B₂) * (WhittakerTermNorm b σ a Φ₁ p.1 * WhittakerTermNorm b σ c Φ₂ p.2)) (νD μ D) :=
    (Integrable.mul_prod i₁ i₂).const_mul _
  have cm := (tw_cont b C hκ ca ca' cc cc' r₁ r₂).aestronglyMeasurable (μ := νD μ D)
  have pt : ∀ p : G K n × G K n, ‖FoldedFourVectorTerm b C κ a a' c c' Φ₁ Φ₂ p.1 p.2‖ ≤ (c₀ * B₁ * B₂) * (WhittakerTermNorm b σ a Φ₁ p.1 * WhittakerTermNorm b σ c Φ₂ p.2) := fun p => by
    simp only [FoldedFourVectorTerm]
    rw [norm_mul, norm_mul]
    have h1 : ‖PartialWhittakerCoefficient (χb K b) 1 a p.1 * PartialWhittakerCoefficient (χb K (!b)) 1 a' p.1 * Φ₁ (lr p.1)‖ ≤ B₁ * (‖PartialWhittakerCoefficient (χb K b) 1 a p.1‖ * ‖Φ₁ (lr p.1)‖) := by
      rw [norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_left (b₁ p.1) (norm_nonneg (PartialWhittakerCoefficient (χb K b) 1 a p.1))
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (Φ₁ (lr p.1)))
      linarith
    have h2 : ‖PartialWhittakerCoefficient (χb K b) 1 c p.2 * PartialWhittakerCoefficient (χb K (!b)) 1 c' p.2 * Φ₂ (lr p.2)‖ ≤ B₂ * (‖PartialWhittakerCoefficient (χb K b) 1 c p.2‖ * ‖Φ₂ (lr p.2)‖) := by
      rw [norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_left (b₂ p.2) (norm_nonneg (PartialWhittakerCoefficient (χb K b) 1 c p.2))
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (Φ₂ (lr p.2)))
      linarith
    have a1 : 0 ≤ ad p.1 ^ σ := Real.rpow_nonneg (RankinSelbergTheory.ad_pos _).le _
    have a2 : 0 ≤ ad p.2 ^ σ := Real.rpow_nonneg (RankinSelbergTheory.ad_pos _).le _
    calc _ ≤ (c₀ * (ad p.1 ^ σ * ad p.2 ^ σ)) * (B₁ * (‖PartialWhittakerCoefficient (χb K b) 1 a p.1‖ * ‖Φ₁ (lr p.1)‖)) * (B₂ * (‖PartialWhittakerCoefficient (χb K b) 1 c p.2‖ * ‖Φ₂ (lr p.2)‖)) := by
          gcongr
          exact hw _ _
      _ = _ := by simp only [WhittakerTermNorm]; ring
  have int : Integrable (fun p : G K n × G K n => FoldedFourVectorTerm b C κ a a' c c' Φ₁ Φ₂ p.1 p.2) (νD μ D) :=
    dom.mono' cm (.of_forall pt)
  refine ⟨int, ?_⟩
  have := integral_mono int.norm dom pt
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_prod_mul (f := WhittakerTermNorm b σ a Φ₁) (g := WhittakerTermNorm b σ c Φ₂)]
section kw
variable {ι₁ ι₂ : Type} {C : UnitaryIdeleCharacterPair K} {κ : ℝ → ℂ} {k₁ k₂ : G K n → G K n → ℂ} {φ₁ ψ₁ : ι₁ → G K n → ℂ} {φ₂ ψ₂ : ι₂ → G K n → ℂ}
    {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ}
theorem hasSum_foldedKernelIntegrand (b : Bool) (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂) (z y : G K n) :
    HasSum (fun p : ι₁ × ι₂ => FoldedFourVectorTerm b C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ z y) (FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (z, y)) := by
  obtain ⟨n₁, h₁⟩ := summable_and_hasSum_doubleWhittakerCoefficient b e₁ z y
  obtain ⟨n₂, h₂⟩ := summable_and_hasSum_doubleWhittakerCoefficient (!b) e₂ z y
  have := hs_prod (wt C κ z y * Φ₁ (lr z) * Φ₂ (lr y)) n₁ h₁ n₂ h₂
  have e2 : FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (z, y) = _ := al₂ _ _ _ _ _
  rw [e2]
  have e1 : (fun p : ι₁ × ι₂ => FoldedFourVectorTerm b C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ z y) = _ :=
    funext fun p => al₁ _ _ _ _ _ _ _
  rw [e1]
  exact this
theorem hasSum_integral_foldedKernelIntegrand {σ : ℝ} (hσ : WhittakerL1BoundAt K n σ) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (C : UnitaryIdeleCharacterPair K) (hκ : Kap κ)
    (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂) (r₁ : Rap Φ₁) (r₂ : Rap Φ₂) (b : Bool) :
    Integrable (FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂) (νD μ D) ∧
    HasSum (fun p : ι₁ × ι₂ => ∫ x, FoldedFourVectorTerm b C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ x.1 x.2 ∂(νD μ D))
      (∫ x, FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ x ∂(νD μ D)) := by
  have := e₁.1
  have := e₂.1
  obtain ⟨c, c0, hw⟩ := wt_bd (n := n) C hκ σ
  obtain ⟨U, Uo, hU⟩ := e₁.2.1
  obtain ⟨V, Vo, hV⟩ := e₂.2.1
  obtain ⟨U', U'o, hU'⟩ := RankinSelbergTheory.EqualRankIntegral.exists_open_subgroup_fix_inverseTranspose Uo
  obtain ⟨m₁, C₁, h₁⟩ := hσ μ D U Φ₁ hμ hD Uo r₁ σ le_rfl
  obtain ⟨m₂, C₂, h₂⟩ := hσ μ D U' Φ₂ hμ hD U'o r₂ σ le_rfl
  obtain ⟨c₂, c₂0, hti⟩ := RankinSelbergTheory.EqualRankIntegral.exists_sem_bound_ti (K := K) (n := n) (max m₁ m₂)
  obtain ⟨a, d, hab, sa, sb⟩ := e₁.2.2.1 (max m₁ m₂)
  obtain ⟨a', d', hab', sa', sb'⟩ := e₂.2.2.1 0
  have a0 : ∀ i, 0 ≤ a i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab i).1
  have b0 : ∀ i, 0 ≤ d i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab i).2
  have a0' : ∀ i, 0 ≤ a' i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab' i).1
  have b0' : ∀ i, 0 ≤ d' i := fun i => RankinSelbergTheory.A1.RightDerivativesBounded.nn (hab' i).2
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) (!b)
  let F : ι₁ × ι₂ → G K n × G K n → ℂ := fun p x => FoldedFourVectorTerm b C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ x.1 x.2
  have core : ∀ p, Integrable (F p) (νD μ D) ∧
      ∫ x, ‖F p x‖ ∂(νD μ D) ≤ (c * C₁ * C₂ * c₂) * ((a p.1 * d p.1) * (a' p.2 * d' p.2)) := fun p => by
    have S₁ := (hU p.1).1
    have S₂ : IsSmoothBoundedCuspidal (st (ψ₁ p.1)) := sc_st (hU p.1).2.1
    have T₁ := h₁ b (φ₁ p.1) (a p.1) S₁ (hU p.1).2.2.1 (RankinSelbergTheory.A1.RightDerivativesBounded.mono (hab p.1).1 (le_max_left _ _) le_rfl)
    have T₂ := h₂ b (st (ψ₁ p.1)) (c₂ * d p.1) S₂ (hU' _ (fix_star (hU p.1).2.2.2))
      (RankinSelbergTheory.A1.RightDerivativesBounded.mono (hti _ _ (RankinSelbergTheory.L2.sc_star (hU p.1).2.1).sm (seminormBound_star (hab p.1).2)) (le_max_right _ _) le_rfl)
    have R := tw_core (μ := μ) (D := D) b C hκ c0 hw (a' := φ₂ p.2) (c' := st (ψ₂ p.2)) (B₁ := a' p.2) (B₂ := d' p.2)
      S₁.cont (hV p.2).1.cont S₂.cont (sc_st (hV p.2).2.1).cont r₁ r₂
      (norm_whittakerCoeff_le hχ fun g => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab' p.2).1 g)
      (norm_whittakerCoeff_le hχ fun g => by rw [st_apply, RCLike.norm_conj]; exact RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab' p.2).2 _) T₁.1 T₂.1
    refine ⟨R.1, R.2.trans ?_⟩
    have I₁ : 0 ≤ ∫ z in D, WhittakerTermNorm b σ (φ₁ p.1) Φ₁ z ∂μ := integral_nonneg fun z => by
      have := Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le σ
      simp only [WhittakerTermNorm]; positivity
    have I₂ : 0 ≤ ∫ z in D, WhittakerTermNorm b σ (st (ψ₁ p.1)) Φ₂ z ∂μ := integral_nonneg fun z => by
      have := Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le σ
      simp only [WhittakerTermNorm]; positivity
    have P := mul_le_mul T₁.2 T₂.2 I₂ (I₁.trans T₁.2)
    have := mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg c0 (a0' p.2)) (b0' p.2))
    refine this.trans (le_of_eq ?_)
    ring
  have sm : Summable fun p : ι₁ × ι₂ => ∫ x, ‖F p x‖ ∂(νD μ D) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) (fun p => (core p).2) ?_
    exact (Summable.mul_of_nonneg (sum_ab a0 b0 sa sb) (sum_ab a0' b0' sa' sb')
      (fun i => mul_nonneg (a0 i) (b0 i)) (fun i => mul_nonneg (a0' i) (b0' i))).mul_left _
  exact hs_int (fun p => (core p).1) sm (g := FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂) fun x => hasSum_foldedKernelIntegrand b e₁ e₂ x.1 x.2
theorem integral_foldedKernelIntegrand_false_eq_true (hn : 0 < n) (hD : IsRationalFundamentalDomain 0 μ D) (e₁ : IsKernelExpansion k₁ φ₁ ψ₁) (e₂ : IsKernelExpansion k₂ φ₂ ψ₂)
    (it : Integrable (FoldedKernelIntegrand true C κ k₁ k₂ Φ₁ Φ₂) (νD μ D)) (jf : Integrable (FoldedKernelIntegrand false C κ k₁ k₂ Φ₁ Φ₂) (νD μ D)) :
    ∫ x, FoldedKernelIntegrand false C κ k₁ k₂ Φ₁ Φ₂ x ∂(νD μ D) = ∫ x, FoldedKernelIntegrand true C κ k₁ k₂ Φ₁ Φ₂ x ∂(νD μ D) := by
  obtain ⟨τ, hτ⟩ := exists_signMatrix_eq_diagonal (K := K) (n := n)
  rw [← lam_prod (f := fun z y => FoldedKernelIntegrand false C κ k₁ k₂ Φ₁ Φ₂ (z, y)) jf,
    ← lam_prod (f := fun z y => FoldedKernelIntegrand true C κ k₁ k₂ Φ₁ Φ₂ (z, y)) it]
  have T := translate hD τ (F := fun z => ∫ y in D, FoldedKernelIntegrand true C κ k₁ k₂ Φ₁ Φ₂ (z, y) ∂μ) fun δ hδ x =>
    integral_congr_ae (.of_forall fun y => foldedKernelIntegrand_unitriangular_mul_left hn e₁ e₂ true (UnitaryConverseTheorem.UnfoldingMajorants.uni_rat hδ) x y)
  rw [← hτ] at T
  rw [← T]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have T' := translate hD τ (F := fun y => FoldedKernelIntegrand true C κ k₁ k₂ Φ₁ Φ₂ (rationalToAdelicGL₄ K _ (bt K n) * z, y)) fun δ hδ x =>
    KW_mul_left_of_uniT hn e₁ e₂ true (UnitaryConverseTheorem.UnfoldingMajorants.uni_rat hδ) _ x
  rw [← hτ] at T'
  show _ = ∫ y in D, FoldedKernelIntegrand true C κ k₁ k₂ Φ₁ Φ₂ (rationalToAdelicGL₄ K _ (bt K n) * z, y) ∂μ
  rw [← T']
  exact integral_congr_ae (.of_forall fun y => (foldedKernelIntegrand_translate_eq_not hn e₁ e₂ true z y).symm)
end kw
theorem integral_whittakerCoeff_mul_fold (hn : 0 < n) (hD : IsRationalFundamentalDomain 0 μ D) {σ : ℝ} {c d : G K n → ℂ} (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d) {Φ : AdelicRowVector K (Fin n) → ℂ} (r : Rap Φ)
    (i : IntegrableOn (WhittakerL1Density σ c Φ) D μ) {ρ₀ : G K n → ℂ} (cρ : Continuous ρ₀) (nρ : IsAdelicUnipotentInvariant ρ₀) {M : ℝ}
    (hM : ∀ y, ‖ρ₀ y‖ ≤ M * ad y ^ σ) :
    ∫ y in D, PartialWhittakerCoefficient (χb K true) 1 c y * d y * (ρ₀ y * Φ (lr y)) ∂μ =
      ∫ y in D, PartialWhittakerCoefficient (χb K true) 1 c y * PartialWhittakerCoefficient (χb K false) 1 d y * (ρ₀ y * Φ (lr y)) ∂μ := by
  refine UnipotentFoldingMellin.fold hn hD sc sd (cρ.mul (continuous_rapidDecay_lastRow r)).measurable (fun u hu g => ?_) ?_
  · show ρ₀ (u * g) * Φ (lr (u * g)) = ρ₀ g * Φ (lr g)
    rw [nρ u hu g, RankinSelbergTheory.C2.lr_N hn u hu g]
  · refine (i.const_mul M).mono' ((((continuous_whittakerCoeff true sc.cont).norm).mul (cρ.mul (continuous_rapidDecay_lastRow r)).norm).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_mul]
    have := mul_le_mul_of_nonneg_right (hM y) (mul_nonneg (norm_nonneg (PartialWhittakerCoefficient (χb K true) 1 c y)) (norm_nonneg (Φ (lr y))))
    calc _ = ‖ρ₀ y‖ * (‖PartialWhittakerCoefficient (χb K true) 1 c y‖ * ‖Φ (lr y)‖) := by ring
      _ ≤ _ := this
      _ = _ := by simp only [WhittakerL1Density]; ring
theorem lam_fold (hn : 0 < n) (hD : IsRationalFundamentalDomain 0 μ D) (C : UnitaryIdeleCharacterPair K) {κ : ℝ → ℂ} (hκ : Kap κ) {σ c₀ : ℝ} (c0 : 0 ≤ c₀)
    (hw : ∀ z y : G K n, ‖wt C κ z y‖ ≤ c₀ * (ad z ^ σ * ad y ^ σ))
    {a b c d : G K n → ℂ} {Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ} (sa : IsSmoothBoundedCuspidal a) (sb : IsSmoothBoundedCuspidal b) (sc : IsSmoothBoundedCuspidal c) (sd : IsSmoothBoundedCuspidal d) (r₁ : Rap Φ₁) (r₂ : Rap Φ₂)
    (ia : IntegrableOn (WhittakerL1Density σ a Φ₁) D μ) (ic : IntegrableOn (WhittakerL1Density σ c Φ₂) D μ) :
    Lam C μ D κ a b c d Φ₁ Φ₂ = ∫ x, FoldedFourVectorTerm true C κ a b c d Φ₁ Φ₂ x.1 x.2 ∂(νD μ D) := by
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) false
  obtain ⟨Bb, hb⟩ := sb.bd 0
  obtain ⟨Bd, hd⟩ := sd.bd 0
  set b' := PartialWhittakerCoefficient (χb K false) 1 b with hb'
  set d' := PartialWhittakerCoefficient (χb K false) 1 d with hd'
  have cb' : Continuous b' := continuous_whittakerCoeff false sb.cont
  have cd' : Continuous d' := continuous_whittakerCoeff false sd.cont
  have nb' : ∀ g, ‖b' g‖ ≤ Bb := norm_whittakerCoeff_le hχ (RankinSelbergTheory.EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero hb)
  have nd' : ∀ g, ‖d' g‖ ≤ Bd := norm_whittakerCoeff_le hχ (RankinSelbergTheory.EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero hd)
  have I1 := (lam_core (μ := μ) (D := D) C hκ c0 hw sa.cont sb.cont sc.cont cd' r₁ r₂ (RankinSelbergTheory.EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero hb) nd' ia ic).1
  have I2 := (lam_core (μ := μ) (D := D) C hκ c0 hw sa.cont cb' sc.cont cd' r₁ r₂ nb' nd' ia ic).1
  have S1 : ∀ z, ∫ y in D, FourVectorIntegrand C κ a b c d Φ₁ Φ₂ z y ∂μ = ∫ y in D, FourVectorIntegrand C κ a b c d' Φ₁ Φ₂ z y ∂μ := fun z => by
    have F := integral_whittakerCoeff_mul_fold (M := c₀ * ad z ^ σ * ‖HalfIntegrand a b Φ₁ z‖) hn hD sc sd r₂ ic (ρ₀ := fun y => wt C κ z y * HalfIntegrand a b Φ₁ z)
      (((wt_cont C hκ).comp (Continuous.prodMk_right z)).mul continuous_const)
      (fun u hu g => by beta_reduce; rw [weight_unitriangular_mul_right C κ hu]) (fun y => by
        rw [norm_mul]
        have := mul_le_mul_of_nonneg_right (hw z y) (norm_nonneg (HalfIntegrand a b Φ₁ z))
        refine this.trans (le_of_eq ?_)
        ring)
    refine Eq.trans ?_ (F.trans ?_)
    · refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [fourVectorIntegrand_eq_mul_halfIntegrand, HalfIntegrand]; ring
    · refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [fourVectorIntegrand_eq_mul_halfIntegrand, HalfIntegrand, hd']; ring
  have S2 : ∀ y, ∫ z in D, FourVectorIntegrand C κ a b c d' Φ₁ Φ₂ z y ∂μ = ∫ z in D, FourVectorIntegrand C κ a b' c d' Φ₁ Φ₂ z y ∂μ := fun y => by
    have F := integral_whittakerCoeff_mul_fold (M := c₀ * ad y ^ σ * ‖HalfIntegrand c d' Φ₂ y‖) hn hD sa sb r₁ ia (ρ₀ := fun z => wt C κ z y * HalfIntegrand c d' Φ₂ y)
      (((wt_cont C hκ).comp (Continuous.prodMk_left y)).mul continuous_const)
      (fun u hu g => by beta_reduce; rw [wt_Nz C κ hu]) (fun z => by
        rw [norm_mul]
        have := mul_le_mul_of_nonneg_right (hw z y) (norm_nonneg (HalfIntegrand c d' Φ₂ y))
        refine this.trans (le_of_eq ?_)
        ring)
    refine Eq.trans ?_ (F.trans ?_)
    · refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [fourVectorIntegrand_eq_mul_halfIntegrand, HalfIntegrand]; ring
    · refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [fourVectorIntegrand_eq_mul_halfIntegrand, HalfIntegrand, hb']; ring
  have E := lam_prod (f := FourVectorIntegrand C κ a b' c d' Φ₁ Φ₂) I2
  refine Eq.trans ?_ E
  simp only [Lam, S1]
  rw [integral_integral_swap (f := FourVectorIntegrand C κ a b c d' Φ₁ Φ₂) I1, integral_integral_swap (f := FourVectorIntegrand C κ a b' c d' Φ₁ Φ₂) I2]
  simp only [S2]
theorem tw_int {σ : ℝ} (hσ : WhittakerL1BoundAt K n σ) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) {Φ : AdelicRowVector K (Fin n) → ℂ} (r : Rap Φ)
    {a : G K n → ℂ} (s : IsSmoothBoundedCuspidal a) : IntegrableOn (WhittakerL1Density σ a Φ) D μ := by
  obtain ⟨U, Uo, f⟩ := s.lev
  obtain ⟨m, C, h⟩ := hσ μ D U Φ hμ hD Uo r σ le_rfl
  obtain ⟨B, hB⟩ := s.bd m
  exact (h true a B s f hB).1
end KernelFolding
open KernelFolding TermwiseIntegrationLemmas in
theorem KernelFolding.foldA (h : WhittakerL1Bound) (he : TermwiseIntegration) : FoldingCharacterChange := by
  intro K _ _ n hn C μ D κ k₁ k₂ Φ₁ Φ₂ b hμ hD hκ ⟨ι₁, φ₁, ψ₁, e₁⟩ ⟨ι₂, φ₂, ψ₂, e₂⟩ r₁ r₂
  have := hμ
  obtain ⟨σ, hσ⟩ := h K n hn
  have hσ' : WhittakerL1BoundAt K n σ := hσ
  obtain ⟨E₁, E₂⟩ := he K n hn C μ D κ k₁ k₂ ι₁ ι₂ φ₁ ψ₁ φ₂ ψ₂ Φ₁ Φ₂ hμ hD hκ e₁ e₂ r₁ r₂
  have Mt := hasSum_integral_foldedKernelIntegrand hσ' hμ hD C hκ e₁ e₂ r₁ r₂ true
  have Mf := hasSum_integral_foldedKernelIntegrand hσ' hμ hD C hκ e₁ e₂ r₁ r₂ false
  obtain ⟨c₀, c0, hw⟩ := wt_bd (n := n) C hκ σ
  have key : ∫ p, TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂ p.1 p.2 ∂(νD μ D) = ∫ p, FoldedKernelIntegrand true C κ k₁ k₂ Φ₁ Φ₂ p ∂(νD μ D) := by
    rw [← lam_prod (f := TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂) E₁]
    have e : (fun p : ι₁ × ι₂ => Lam C μ D κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂) =
        fun p => ∫ x, FoldedFourVectorTerm true C κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂ x.1 x.2 ∂(νD μ D) := funext fun p =>
      lam_fold hn hD C hκ c0 hw (ex_sc e₁ p.1).1 (ex_sc e₂ p.2).1 (ex_sc e₁ p.1).2 (ex_sc e₂ p.2).2 r₁ r₂
        (tw_int hσ' hμ hD r₁ (ex_sc e₁ p.1).1) (tw_int hσ' hμ hD r₂ (ex_sc e₁ p.1).2)
    rw [e] at E₂
    exact E₂.unique Mt.2
  refine ⟨continuous_foldedKernelIntegrand hκ e₁ e₂ r₁ r₂ b, fun y u hu g => foldedKernelIntegrand_unitriangular_mul_left hn e₁ e₂ b hu g y, fun z u hu g => KW_mul_left_of_uniT hn e₁ e₂ b hu z g, ?_, ?_⟩
  · cases b
    · exact Mf.1
    · exact Mt.1
  · cases b
    · exact key.trans (integral_foldedKernelIntegrand_false_eq_true hn hD e₁ e₂ Mt.1 Mf.1).symm
    · exact key
end CyclicBaseChange.E.S
end
end
section
namespace CyclicBaseChange.E.S
theorem fold (hw : WhittakerL1Bound) (he : TermwiseIntegration) : FoldingCharacterChange := KernelFolding.foldA hw he
end CyclicBaseChange.E.S
end
