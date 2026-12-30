import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ProductFunctions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
theorem smooth_act {Y : Type} [TopologicalSpace Y] (A : H → Y → Y) (hA : Continuous fun p : H × Y => A p.1 p.2)
    (h1 : ∀ y, A 1 y = y) (hi : ∀ u y, A u⁻¹ (A u y) = y) {f : Y → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) :
    ∀ᶠ u in 𝓝 (1 : H), ∀ y, f (A u y) = f y := by
  have e : ∀ᶠ u in 𝓝 (1 : H), ∀ y ∈ tsupport f, f (A u y) = f y :=
    hf.2.isCompact.eventually_forall_of_forall_eventually fun y _ => by
      have a1 := (hf.1.comp_continuous hA).eventually_eq ((1 : H), y)
      have a2 := (hf.1.comp_continuous (continuous_snd (X := H) (Y := Y))).eventually_eq ((1 : H), y)
      filter_upwards [a1, a2] with p b1 b2
      simp only [Function.comp, h1] at b1 b2
      exact b1.trans b2.symm
  have e' : ∀ᶠ u in 𝓝 (1 : H), ∀ y ∈ tsupport f, f (A u⁻¹ y) = f y :=
    (continuous_inv.tendsto' (1 : H) 1 inv_one).eventually e
  filter_upwards [e, e'] with u b1 b2 y
  by_cases m : y ∈ tsupport f
  · exact b1 y m
  by_cases m' : A u y ∈ tsupport f
  · have := b2 _ m'
    rw [hi] at this
    exact this.symm
  · rw [image_eq_zero_of_notMem_tsupport m, image_eq_zero_of_notMem_tsupport m']
theorem cosets {U : Subgroup H} (hU : IsOpen (U : Set H)) {A : Set H} (hA : IsCompact A)
    (hst : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ A) :
    ∃ s : Finset H, (∀ k ∈ s, k ∈ A) ∧ ∀ a ∈ A, ∃! k, k ∈ s ∧ k⁻¹ * a ∈ U := by
  let ρ : H → H := fun a => ((a : H ⧸ U)).out
  have hρ : ∀ a, a⁻¹ * ρ a ∈ U := fun a => QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : H ⧸ U)).symm
  have hρ' : ∀ a b, a⁻¹ * b ∈ U → ρ a = ρ b := fun a b h => by
    show ((a : H ⧸ U)).out = ((b : H ⧸ U)).out
    rw [QuotientGroup.eq.2 h]
  have nh : ∀ a ∈ A, {b | a⁻¹ * b ∈ U} ∈ 𝓝 a := fun a _ => by
    have : IsOpen {b | a⁻¹ * b ∈ U} := hU.preimage (continuous_const.mul continuous_id)
    exact this.mem_nhds (by simp [U.one_mem])
  obtain ⟨t, ht, cov⟩ := hA.elim_nhds_subcover (fun a => {b | a⁻¹ * b ∈ U}) nh
  refine ⟨t.image ρ, fun k hk => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    have := hst b (ht b hb) _ (hρ b)
    simpa using this
  · obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.1 (cov ha)
    have hab' : b⁻¹ * a ∈ U := hab
    refine ⟨ρ b, ⟨Finset.mem_image_of_mem _ hb, ?_⟩, ?_⟩
    · have := U.mul_mem (U.inv_mem (hρ b)) hab'
      simpa [mul_assoc] using this
    · rintro k ⟨hk, hka⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
      have h1 : (ρ c)⁻¹ * a ∈ U := hka
      have h2 : c⁻¹ * a ∈ U := by
        have := U.mul_mem (hρ c) h1
        simpa [mul_assoc] using this
      apply hρ'
      have := U.mul_mem h2 (U.inv_mem hab')
      simpa [mul_assoc] using this
theorem cosetsR {U : Subgroup H} (hU : IsOpen (U : Set H)) {A : Set H} (hA : IsCompact A)
    (hst : ∀ a ∈ A, ∀ u ∈ U, u * a ∈ A) :
    ∃ s : Finset H, (∀ k ∈ s, k ∈ A) ∧ ∀ a ∈ A, ∃! k, k ∈ s ∧ a * k⁻¹ ∈ U := by
  obtain ⟨s, h1, h2⟩ := cosets hU (A := A⁻¹) hA.inv fun a ha u hu => by
    have := hst _ ha _ (U.inv_mem hu)
    simpa using this
  refine ⟨s.image (·⁻¹), fun k hk => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    exact h1 b hb
  · obtain ⟨k, ⟨hk, hka⟩, u⟩ := h2 a⁻¹ (by simpa using ha)
    refine ⟨k⁻¹, ⟨Finset.mem_image_of_mem _ hk, ?_⟩, ?_⟩
    · have := U.inv_mem hka
      simpa using this
    · rintro c ⟨hc, hca⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      have : d = k := u d ⟨hd, by
        have := U.inv_mem hca
        simpa using this⟩
      rw [this]
variable [MeasurableSpace H] [BorelSpace H]
theorem meas_cells (μ : Measure H) {A : Set H} {s : Finset H} {T : H → Set H} {m : ℝ≥0∞}
    (hT : ∀ k ∈ s, MeasurableSet (T k)) (hm : ∀ k ∈ s, μ (T k) = m) (hsub : ∀ k ∈ s, T k ⊆ A)
    (hp : ∀ a ∈ A, ∃! k, k ∈ s ∧ a ∈ T k) : μ A = s.card * m := by
  have e : A = ⋃ k ∈ s, T k := by
    ext a
    constructor
    · intro h
      obtain ⟨k, ⟨a1, a2⟩, _⟩ := hp a h
      exact Set.mem_iUnion₂.2 ⟨k, a1, a2⟩
    · intro h
      obtain ⟨k, a1, a2⟩ := Set.mem_iUnion₂.1 h
      exact hsub k a1 a2
  rw [e, measure_biUnion_finset (fun a ha b hb n => Set.disjoint_left.2 fun z z1 z2 => n
    ((hp z (hsub a ha z1)).unique ⟨ha, z1⟩ ⟨hb, z2⟩)) hT, Finset.sum_congr rfl hm]
  simp
theorem avg_int (μ : Measure H) [μ.IsHaarMeasure] {Kc U : Subgroup H} (hKo : IsOpen (Kc : Set H))
    (hK1 : μ Kc = 1) (hU : IsOpen (U : Set H)) (hUK : U ≤ Kc) {s : Finset H} (hs : ∀ k ∈ s, k ∈ Kc)
    (hp : ∀ a ∈ Kc, ∃! k, k ∈ s ∧ k⁻¹ * a ∈ U) {f : H → ℂ} (hf : ∀ b, ∀ u ∈ U, f (b * u) = f b)
    (h0 : ∀ b, b ∉ Kc → f b = 0) : ∫ b, f b ∂μ = (s.card : ℂ)⁻¹ * ∑ k ∈ s, f k := by
  have mU : MeasurableSet (U : Set H) := hU.measurableSet
  have mT : ∀ k : H, MeasurableSet {b | k⁻¹ * b ∈ U} := fun k => (hU.preimage (continuous_const.mul continuous_id)).measurableSet
  have vT : ∀ k : H, μ {b | k⁻¹ * b ∈ U} = μ U := fun k => measure_preimage_mul μ k⁻¹ (U : Set H)
  have sub : ∀ k ∈ s, {b | k⁻¹ * b ∈ U} ⊆ (Kc : Set H) := fun k hk b hb => by
    have := Kc.mul_mem (hs k hk) (hUK hb)
    simpa using this
  have c1 := meas_cells μ (A := (Kc : Set H)) (s := s) (T := fun k => {b | k⁻¹ * b ∈ U}) (m := μ U)
    (fun k _ => mT k) (fun k _ => vT k) sub hp
  rw [hK1] at c1
  have fin : μ U ≠ ⊤ := fun h => by
    rw [h] at c1
    have s0 : s.card ≠ 0 := fun e => by rw [e] at c1; simp at c1
    simp [s0] at c1
  have c2 : (s.card : ℝ) * (μ U).toReal = 1 := by
    have := congrArg ENNReal.toReal c1
    simpa using this.symm
  have dec : f = fun b => ∑ k ∈ s, ({b | k⁻¹ * b ∈ U} : Set H).indicator (fun _ => f k) b := by
    funext b
    by_cases hb : b ∈ Kc
    · obtain ⟨k, ⟨k1, k2⟩, u⟩ := hp b hb
      rw [Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem (show b ∈ {b | k⁻¹ * b ∈ U} from k2)]
        have := hf k _ k2
        simpa using this
      · intro c hc n
        exact Set.indicator_of_notMem (s := {b | c⁻¹ * b ∈ U}) (fun m => n (u c ⟨hc, m⟩)) _
      · exact fun n => absurd k1 n
    · rw [h0 b hb]
      exact (Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (fun m => hb (sub k hk m)) _).symm
  have fT : ∀ k, μ {b | k⁻¹ * b ∈ U} ≠ ⊤ := fun k => by rw [vT]; exact fin
  have iT : ∀ k ∈ s, Integrable (({b | k⁻¹ * b ∈ U} : Set H).indicator (fun _ => f k)) μ := fun k _ =>
    (integrable_indicator_iff (mT k)).2 (integrableOn_const (fT k))
  rw [dec, integral_finsetSum _ iT]
  have : ∀ k ∈ s, ∫ b, ({b | k⁻¹ * b ∈ U} : Set H).indicator (fun _ => f k) b ∂μ = ((μ U).toReal : ℂ) * f k := fun k _ => by
    rw [integral_indicator (mT k), setIntegral_const]
    simp [Measure.real, vT, Complex.real_smul]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  congr 1
  · have s0 : (s.card : ℝ) ≠ 0 := fun e => by rw [e] at c2; simp at c2
    have : (μ U).toReal = (s.card : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right c2
    rw [this]
    simp
  · rw [← dec]
end gen
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
abbrev LocalGL₅ (v : Pl K) (k : ℕ) : Type := GLv (Fin k) v
def IsUnipotentInvariantFiniteTorusSupport (f : LocalGL₅ v k → ℂ) : Prop := Continuous f ∧ (∀ u, SymplecticTransfer.UniT u → ∀ g, f (u * g) = f g) ∧
  ∃ T : Set (Fin k → ℤ), T.Finite ∧ ∀ μ ∉ T, ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), f (SymplecticTransfer.tμ k v μ * κ) = 0
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem IsUnipotentInvariantFiniteTorusSupport.int {f : LocalGL₅ v k → ℂ} (h : IsUnipotentInvariantFiniteTorusSupport f) : Integrable f (mN k v) := by
  obtain ⟨c, n, T, hT, z⟩ := h
  refine ⟨c.aestronglyMeasurable, ?_⟩
  have := SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)
  have cs : CompactSpace (SymplecticTransfer.IntegralGLSubgroup v (Fin k)) := isCompact_iff_compactSpace.1 this
  show ∫⁻ a, ‖f a‖ₑ ∂(mN k v) < ⊤
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lm (fun y => ‖f y‖ₑ) c.enorm.measurable]
  rw [tsum_eq_sum (s := hT.toFinset) fun μ hμ => by
    have : ∀ κ : SymplecticTransfer.IntegralGLSubgroup v (Fin k), ‖f (SymplecticTransfer.tμ k v μ * κ.1)‖ₑ = 0 := fun κ => by
      rw [z μ (by simpa using hμ) κ.1 κ.2]; simp
    simp [this]]
  refine ENNReal.sum_lt_top.2 fun μ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have i : Integrable (fun κ : SymplecticTransfer.IntegralGLSubgroup v (Fin k) => f (SymplecticTransfer.tμ k v μ * κ.1)) (SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup v (Fin k)) Set.univ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  exact i.2
theorem continuous_of_eventually_mul_right_invariant {f : LocalGL₅ v k → ℂ} (h : ∀ᶠ u in 𝓝 (1 : LocalGL₅ v k), ∀ x, f (x * u) = f x) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have t : Tendsto (fun y : LocalGL₅ v k => x⁻¹ * y) (𝓝 x) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' x 1 (inv_mul_cancel x)
  filter_upwards [t.eventually h] with y hy
  have := hy x
  simpa using this
set_option backward.isDefEq.respectTransparency false in
theorem unipotentQuotientIntegral_add {f g : LocalGL₅ v k → ℂ} (hf : IsUnipotentInvariantFiniteTorusSupport f) (hg : IsUnipotentInvariantFiniteTorusSupport g) :
    intN (fun x => f x + g x) = intN f + intN g := by
  have : Integrable (fun x => f x + g x) (mN k v) := hf.int.add hg.int
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ this (hf.1.add hg.1), LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hf.int hf.1, LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hg.int hg.1, integral_add hf.int hg.int]
set_option backward.isDefEq.respectTransparency false in
theorem unipotentQuotientIntegral_smul {f : LocalGL₅ v k → ℂ} (hf : IsUnipotentInvariantFiniteTorusSupport f) (c : ℂ) : intN (fun x => c * f x) = c * intN f := by
  have : Integrable (fun x => c * f x) (mN k v) := hf.int.const_mul c
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ this (continuous_const.mul hf.1), LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hf.int hf.1, integral_const_mul]
set_option backward.isDefEq.respectTransparency false in
theorem unipotentQuotientIntegral_mul_right {f : LocalGL₅ v k → ℂ} (hf : IsUnipotentInvariantFiniteTorusSupport f) (g : LocalGL₅ v k) : intN (fun x => f (x * g)) = intN f := by
  have c : Continuous fun x => f (x * g) := hf.1.comp (continuous_mul_const g)
  have i : Integrable (fun x => f (x * g)) (mN k v) := by
    refine ⟨c.aestronglyMeasurable, ?_⟩
    show ∫⁻ a, ‖f (a * g)‖ₑ ∂(mN k v) < ⊤
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lintegral_mN_mul_right (f := fun y => ‖f y‖ₑ) hf.1.enorm.measurable (fun u hu y => by rw [hf.2.1 u hu]) g]
    exact hf.int.2
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ i c, LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hf.int hf.1]
  exact LocalHarmonicAnalysis.MirabolicRankinSelberg.int_inv hf.1 hf.2.1 g
theorem unipotentQuotientIntegral_zero : intN (fun _ : LocalGL₅ v k => (0 : ℂ)) = 0 := by simp [intN]
structure Good (I : LocalGL₅ v k → LocalGL₅ v k → ℂ) : Prop where
  r1 : ∀ᶠ u in 𝓝 (1 : LocalGL₅ v k), ∀ x y, I (x * u) y = I x y
  r2 : ∀ᶠ u in 𝓝 (1 : LocalGL₅ v k), ∀ x y, I x (y * u) = I x y
  n1 : ∀ u, SymplecticTransfer.UniT u → ∀ x y, I (u * x) y = I x y
  n2 : ∀ u, SymplecticTransfer.UniT u → ∀ x y, I x (u * y) = I x y
  f1 : ∃ T : Set (Fin k → ℤ), T.Finite ∧ ∀ μ ∉ T, ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ y, I (SymplecticTransfer.tμ k v μ * κ) y = 0
  f2 : ∃ T : Set (Fin k → ℤ), T.Finite ∧ ∀ μ ∉ T, ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ x, I x (SymplecticTransfer.tμ k v μ * κ) = 0
def dbl (I : LocalGL₅ v k → LocalGL₅ v k → ℂ) : ℂ := intN fun x => intN fun y => I x y
theorem Good.inner {I : LocalGL₅ v k → LocalGL₅ v k → ℂ} (h : Good I) (x : LocalGL₅ v k) : IsUnipotentInvariantFiniteTorusSupport (I x) :=
  ⟨continuous_of_eventually_mul_right_invariant (h.r2.mono fun u a y => a x y), fun u hu g => h.n2 u hu x g, let ⟨T, a, b⟩ := h.f2; ⟨T, a, fun μ m κ c => b μ m κ c x⟩⟩
theorem Good.outer {I : LocalGL₅ v k → LocalGL₅ v k → ℂ} (h : Good I) : IsUnipotentInvariantFiniteTorusSupport fun x => intN fun y => I x y := by
  refine ⟨continuous_of_eventually_mul_right_invariant (h.r1.mono fun u a x => congrArg intN (funext fun y => a x y)), fun u hu x => congrArg intN (funext fun y => h.n1 u hu x y), ?_⟩
  · obtain ⟨T, a, b⟩ := h.f1
    refine ⟨T, a, fun μ m κ c => ?_⟩
    have : (fun y => I (SymplecticTransfer.tμ k v μ * κ) y) = fun _ => 0 := funext fun y => b μ m κ c y
    show intN (fun y => I (SymplecticTransfer.tμ k v μ * κ) y) = 0
    rw [this, unipotentQuotientIntegral_zero]
theorem dbl_add {I J : LocalGL₅ v k → LocalGL₅ v k → ℂ} (a : Good I) (b : Good J) :
    dbl (fun x y => I x y + J x y) = dbl I + dbl J := by
  unfold dbl
  rw [← unipotentQuotientIntegral_add a.outer b.outer]
  congr 1; funext x
  exact unipotentQuotientIntegral_add (a.inner x) (b.inner x)
theorem dbl_smul {I : LocalGL₅ v k → LocalGL₅ v k → ℂ} (a : Good I) (c : ℂ) : dbl (fun x y => c * I x y) = c * dbl I := by
  unfold dbl
  rw [← unipotentQuotientIntegral_smul a.outer c]
  congr 1; funext x
  exact unipotentQuotientIntegral_smul (a.inner x) c
theorem doubleIntegral_mul_right {I : LocalGL₅ v k → LocalGL₅ v k → ℂ} (a : Good I) (x₀ y₀ : LocalGL₅ v k) :
    dbl (fun x y => I (x * x₀) (y * y₀)) = dbl I := by
  unfold dbl
  conv_rhs => rw [← unipotentQuotientIntegral_mul_right a.outer x₀]
  congr 1; funext x
  exact unipotentQuotientIntegral_mul_right (a.inner _) y₀
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
theorem iTv_one : inverseTransposeLocal (1 : LocalGL₅ v k) = 1 := Units.ext (by simp [inverseTransposeLocal])
theorem iTv_mul (a b : LocalGL₅ v k) : inverseTransposeLocal (a * b) = inverseTransposeLocal a * inverseTransposeLocal b := Units.ext (by
  simp [inverseTransposeLocal, Matrix.transpose_mul])
theorem iTv_inv (a : LocalGL₅ v k) : inverseTransposeLocal a⁻¹ = (inverseTransposeLocal a)⁻¹ := Units.ext (by simp [inverseTransposeLocal])
theorem iTv_iTv (a : LocalGL₅ v k) : inverseTransposeLocal (inverseTransposeLocal a) = a := Units.ext (by simp [inverseTransposeLocal])
theorem cont_iTv : Continuous (inverseTransposeLocal : LocalGL₅ v k → LocalGL₅ v k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_val.comp continuous_inv).matrix_transpose
  · exact Units.continuous_val.matrix_transpose
def pairTranslation (u₁ u₂ : LocalGL₅ v k) (y : YL v k) : YL v k :=
  (u₁⁻¹ * y.1 * inverseTransposeLocal u₂, u₁⁻¹ * y.2.1 * inverseTransposeLocal u₂, y.2.2.1 ᵥ* u₁.val, y.2.2.2 ᵥ* u₂.val)
theorem pairTranslation_pairTranslation (a b c d : LocalGL₅ v k) (y : YL v k) : pairTranslation a b (pairTranslation c d y) = pairTranslation (c * a) (d * b) y := by
  simp only [pairTranslation, iTv_mul, _root_.mul_inv_rev, Units.val_mul, vecMul_vecMul, mul_assoc]
theorem pairTranslation_one (y : YL v k) : pairTranslation 1 1 y = y := by
  simp [pairTranslation, iTv_one]
theorem continuous_pairTranslation : Continuous fun p : (LocalGL₅ v k × LocalGL₅ v k) × YL v k => pairTranslation p.1.1 p.1.2 p.2 := by
  have c := cont_iTv (v := v) (k := k)
  unfold pairTranslation
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · exact (((continuous_fst.comp continuous_fst).inv).mul (continuous_fst.comp continuous_snd)).mul (c.comp (continuous_snd.comp continuous_fst))
  · exact (((continuous_fst.comp continuous_fst).inv).mul ((continuous_fst.comp continuous_snd).comp continuous_snd)).mul (c.comp (continuous_snd.comp continuous_fst))
  · exact Continuous.matrix_vecMul (by fun_prop) (Units.continuous_val.comp (continuous_fst.comp continuous_fst))
  · exact Continuous.matrix_vecMul (by fun_prop) (Units.continuous_val.comp (continuous_snd.comp continuous_fst))
theorem continuous_pairTranslation_apply (a b : LocalGL₅ v k) : Continuous (pairTranslation a b) :=
  continuous_pairTranslation.comp (f := fun y : YL v k => ((a, b), y)) (Continuous.prodMk continuous_const continuous_id)
def ha (x₀ y₀ : LocalGL₅ v k) : YL v k ≃ₜ YL v k where
  toFun := pairTranslation x₀ y₀
  invFun := pairTranslation x₀⁻¹ y₀⁻¹
  left_inv y := by
    show pairTranslation x₀⁻¹ y₀⁻¹ (pairTranslation x₀ y₀ y) = y
    rw [pairTranslation_pairTranslation, mul_inv_cancel, mul_inv_cancel, pairTranslation_one]
  right_inv y := by
    show pairTranslation x₀ y₀ (pairTranslation x₀⁻¹ y₀⁻¹ y) = y
    rw [pairTranslation_pairTranslation, inv_mul_cancel, inv_mul_cancel, pairTranslation_one]
  continuous_toFun := continuous_pairTranslation_apply _ _
  continuous_invFun := continuous_pairTranslation_apply _ _
def bp (x y : LocalGL₅ v k) (a : LocalGL₅ v k × LocalGL₅ v k) : YL v k :=
  (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ k ᵥ* x.val, eL _ k ᵥ* y.val)
theorem basePoint_mul (x y u u' : LocalGL₅ v k) (a) : bp (x * u) (y * u') a = pairTranslation u u' (bp x y a) := by
  simp only [bp, pairTranslation, iTv_mul, _root_.mul_inv_rev, Units.val_mul, vecMul_vecMul, mul_assoc]
def DeterminantShellIntegrand (C : UnitaryIdeleCharacterPair K) (Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ) (r : ℝ) (F : YL v k → ℂ) (x y : LocalGL₅ v k) : ℂ :=
  if ‖x.val.det‖ * ‖y.val.det‖ = r then
    (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) * C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det y)) : ℂ) * Δ fun a => F (bp x y a) else 0
theorem determinantShellIntegral_eq_doubleIntegral (C : UnitaryIdeleCharacterPair K) (Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ) (r : ℝ) (F : YL v k → ℂ) : DeterminantShellIntegral C Δ r F = dbl (DeterminantShellIntegrand C Δ r F) := rfl
theorem cc_mul (χ : IdeleGroup₃ K →* ℂˣ) (a b : LocalGL₅ v k) : (χ (localIdeleEmbedding₂ v (GeneralLinearGroup.det (a * b))) : ℂ) =
    χ (localIdeleEmbedding₂ v (GeneralLinearGroup.det a)) * χ (localIdeleEmbedding₂ v (GeneralLinearGroup.det b)) := by
  have : localIdeleEmbedding₂ v (GeneralLinearGroup.det (a * b)) = localIdeleEmbedding₂ v (GeneralLinearGroup.det a) * localIdeleEmbedding₂ v (GeneralLinearGroup.det b) := by
    rw [map_mul]; exact (jIH v).map_mul _ _
  rw [this, map_mul]; rfl
theorem norm_det_mul₂ (a b : LocalGL₅ v k) : ‖(a * b).val.det‖ = ‖a.val.det‖ * ‖b.val.det‖ := by
  simp [Units.val_mul, Matrix.det_mul]
theorem c1 (C : UnitaryIdeleCharacterPair K) {u : LocalGL₅ v k} (h : ‖u.val.det‖ = 1) : (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det u)) : ℂ) = 1 := by
  rw [(C.unr v _ (by simpa using h)).1]; rfl
theorem c2 (C : UnitaryIdeleCharacterPair K) {u : LocalGL₅ v k} (h : ‖u.val.det‖ = 1) : (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det u)) : ℂ) = 1 := by
  rw [(C.unr v _ (by simpa using h)).2]; rfl
def TwistedTranslate (C : UnitaryIdeleCharacterPair K) (x₀ y₀ : LocalGL₅ v k) (F : YL v k → ℂ) (y : YL v k) : ℂ :=
  (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x₀)) * C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det y₀)) : ℂ) * F (pairTranslation x₀ y₀ y)
theorem lcc_RT_of_lcc (C : UnitaryIdeleCharacterPair K) (x₀ y₀ : LocalGL₅ v k) {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (TwistedTranslate C x₀ y₀ F) := by
  have := GeneralProductFunction.locallyConstantCompact_comp_homeomorph₂ (ha x₀ y₀) h
  exact ⟨(IsLocallyConstant.const _).mul this.1, this.2.mul_left⟩
theorem Ig_RT_eq_mul_right (C : UnitaryIdeleCharacterPair K) (Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ) (r : ℝ) (F : YL v k → ℂ) (x₀ y₀ x y : LocalGL₅ v k)
    (h : ‖x₀.val.det‖ * ‖y₀.val.det‖ = 1) : DeterminantShellIntegrand C Δ r (TwistedTranslate C x₀ y₀ F) x y = DeterminantShellIntegrand C Δ r F (x * x₀) (y * y₀) := by
  have e1 : ‖(x * x₀).val.det‖ * ‖(y * y₀).val.det‖ = ‖x.val.det‖ * ‖y.val.det‖ := by
    rw [norm_det_mul₂, norm_det_mul₂, mul_mul_mul_comm, h, mul_one]
  unfold DeterminantShellIntegrand
  rw [e1]
  split_ifs with hr
  · rw [cc_mul, cc_mul]
    have : (fun a => TwistedTranslate C x₀ y₀ F (bp x y a)) = ((C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x₀)) * C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det y₀)) : ℂ)) • fun a => F (bp (x * x₀) (y * y₀) a) := by
      funext a
      simp [TwistedTranslate, basePoint_mul]
    rw [this, map_smul, smul_eq_mul]
    ring
  · rfl
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
theorem slice2 {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) (a b : Fin k → Fv K v) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun p : LocalGL₅ v k × LocalGL₅ v k => F (p.1, p.2, a, b)) := by
  have c : Continuous fun q : YL v k => ((q.1, q.2.1) : LocalGL₅ v k × LocalGL₅ v k) := by fun_prop
  refine ⟨h.1.comp_continuous (by fun_prop), HasCompactSupport.intro (h.2.isCompact.image c) fun z hz => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩
theorem lcc_comp_bp {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) (x y : LocalGL₅ v k) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun a => F (bp x y a) := by
  let e : LocalGL₅ v k ≃ₜ LocalGL₅ v k := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight (inverseTransposeLocal y))
  exact GeneralProductFunction.locallyConstantCompact_comp_homeomorph₂ (e.prodCongr e) (slice2 h (eL _ k ᵥ* x.val) (eL _ k ᵥ* y.val))
theorem sup_one : SymplecticTransfer.supA (1 : Matrix (Fin k) (Fin k) (Fv K v)) = 0 := by
  unfold SymplecticTransfer.supA
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact one_apply_ne h.lt.ne
  · rfl
theorem uni_one : SymplecticTransfer.UniT (1 : LocalGL₅ v k) := fun i j _ => rfl
variable {b : Bool} {Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ}
theorem apply_comp_unipotent_inv_mul (hΔ : IsFourfoldUnipotentEquivariant b Δ) {φ : LocalGL₅ v k × LocalGL₅ v k → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) :
    Δ (fun a => φ (u⁻¹ * a.1, u⁻¹ * a.2)) = Δ φ := by
  have := hΔ φ hφ u 1 u 1 hu uni_one hu uni_one
  simpa [iTv_one, sup_one] using this
theorem form_mul_inverseTranspose_both_eq (hΔ : IsFourfoldUnipotentEquivariant b Δ) {φ : LocalGL₅ v k × LocalGL₅ v k → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) :
    Δ (fun a => φ (a.1 * inverseTransposeLocal u, a.2 * inverseTransposeLocal u)) = Δ φ := by
  have := hΔ φ hφ 1 u 1 u uni_one hu uni_one hu
  simpa [iTv_one, sup_one] using this
theorem eqO1 (hΔ : IsFourfoldUnipotentEquivariant b Δ) {φ : LocalGL₅ v k × LocalGL₅ v k → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) :
    Δ (fun a => φ (u⁻¹ * a.1, a.2)) = RankinSelbergTheory.ψb b v (SymplecticTransfer.supA u.val) * Δ φ := by
  have := hΔ φ hφ u 1 1 1 hu uni_one uni_one uni_one
  simpa [iTv_one, sup_one] using this
theorem form_mul_inverseTranspose_fst_eq_character_mul (hΔ : IsFourfoldUnipotentEquivariant b Δ) {φ : LocalGL₅ v k × LocalGL₅ v k → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) :
    Δ (fun a => φ (a.1 * inverseTransposeLocal u, a.2)) = RankinSelbergTheory.ψb b v (SymplecticTransfer.supA u.val) * Δ φ := by
  have := hΔ φ hφ 1 u 1 1 uni_one hu uni_one uni_one
  simpa [iTv_one, sup_one] using this
theorem uni_det {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) : u.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j h => by
    have h' : j < i := h
    rw [hu i j h'.le, one_apply_ne h'.ne'])]
  exact Finset.prod_eq_one fun i _ => by rw [hu i i le_rfl, one_apply_eq]
theorem e_uni {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) : eL _ k ᵥ* u.val = eL _ k := by
  have : eL (Fv K v) k ᵥ* u.val = eL _ k ᵥ* (1 : Matrix (Fin k) (Fin k) (Fv K v)) := by
    funext j
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val + 1 = k
    · rw [hu i j (Fin.le_def.2 (by have := j.2; omega))]
    · simp [eL, h]
  rw [this, vecMul_one]
theorem Ig_mul_right_of_invariant (C : UnitaryIdeleCharacterPair K) (Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ) (r : ℝ) {F : YL v k → ℂ} {u u' : LocalGL₅ v k}
    (hu : ‖u.val.det‖ = 1) (hu' : ‖u'.val.det‖ = 1) (hF : ∀ y, F (pairTranslation u u' y) = F y) (x y : LocalGL₅ v k) :
    DeterminantShellIntegrand C Δ r F (x * u) (y * u') = DeterminantShellIntegrand C Δ r F x y := by
  unfold DeterminantShellIntegrand
  rw [norm_det_mul₂, norm_det_mul₂, hu, hu', mul_one, mul_one, cc_mul, cc_mul, c1 C hu, c2 C hu', mul_one, mul_one]
  have : (fun a => F (bp (x * u) (y * u') a)) = fun a => F (bp x y a) := funext fun a => by rw [basePoint_mul, hF]
  rw [this]
theorem Ig_uniT_mul_left (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) (x y : LocalGL₅ v k) :
    DeterminantShellIntegrand C Δ r F (u * x) y = DeterminantShellIntegrand C Δ r F x y := by
  have n : ‖u.val.det‖ = 1 := by rw [uni_det hu]; simp
  unfold DeterminantShellIntegrand
  rw [norm_det_mul₂, n, one_mul, cc_mul, c1 C n, one_mul]
  have : (fun a => F (bp (u * x) y a)) = fun a => (fun a' => F (bp x y a')) (u⁻¹ * a.1, u⁻¹ * a.2) := funext fun a => by
    simp only [bp, _root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, e_uni hu, mul_assoc]
  rw [this, apply_comp_unipotent_inv_mul hΔ (lcc_comp_bp hF x y) hu]
theorem Ig_uniT_mul_right (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) {u : LocalGL₅ v k} (hu : SymplecticTransfer.UniT u) (x y : LocalGL₅ v k) :
    DeterminantShellIntegrand C Δ r F x (u * y) = DeterminantShellIntegrand C Δ r F x y := by
  have n : ‖u.val.det‖ = 1 := by rw [uni_det hu]; simp
  unfold DeterminantShellIntegrand
  rw [norm_det_mul₂, n, one_mul, cc_mul, c2 C n, one_mul]
  have : (fun a => F (bp x (u * y) a)) = fun a => (fun a' => F (bp x y a')) (a.1 * inverseTransposeLocal u, a.2 * inverseTransposeLocal u) := funext fun a => by
    simp only [bp, iTv_mul, Units.val_mul, ← vecMul_vecMul, e_uni hu, mul_assoc]
  rw [this, form_mul_inverseTranspose_both_eq hΔ (lcc_comp_bp hF x y) hu]
def P1 (F : YL v k → ℂ) (z : LocalGL₅ v k) : Prop := ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ b₁ b₂ p q, F ((κ⁻¹ * z * κ)⁻¹ * b₁, b₂, p, q) = F (b₁, b₂, p, q)
def P2 (F : YL v k → ℂ) (z : LocalGL₅ v k) : Prop := ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ b₁ b₂ p q, F (b₁ * inverseTransposeLocal (κ⁻¹ * z * κ), b₂, p, q) = F (b₁, b₂, p, q)
theorem conj_ev {Q : LocalGL₅ v k → Prop} (h : ∀ᶠ u in 𝓝 (1 : LocalGL₅ v k), Q u) :
    ∀ᶠ z in 𝓝 (1 : LocalGL₅ v k), ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), Q (κ⁻¹ * z * κ) := by
  refine (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)).eventually_forall_of_forall_eventually fun κ _ => ?_
  have c : Continuous fun p : LocalGL₅ v k × LocalGL₅ v k => p.2⁻¹ * p.1 * p.2 := by fun_prop
  exact (c.tendsto' ((1 : LocalGL₅ v k), κ) 1 (by simp)).eventually h
theorem P_ev {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : ∀ᶠ z in 𝓝 (1 : LocalGL₅ v k), P1 F z ∧ P2 F z := by
  have c1' : Continuous fun p : LocalGL₅ v k × YL v k => ((p.1⁻¹ * p.2.1, p.2.2) : YL v k) :=
    (continuous_fst.inv.mul continuous_snd.fst).prodMk continuous_snd.snd
  have c2' : Continuous fun p : LocalGL₅ v k × YL v k => ((p.2.1 * inverseTransposeLocal p.1, p.2.2) : YL v k) := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp continuous_snd).mul (cont_iTv.comp continuous_fst)
    · exact continuous_snd.comp continuous_snd
  have e1 := @smooth_act (LocalGL₅ v k) _ _ _ (YL v k) instTopologicalSpaceProd (fun u y => ((u⁻¹ * y.1, y.2) : YL v k)) c1' (fun y => by simp)
    (fun u y => by simp) F hF
  have e2 := @smooth_act (LocalGL₅ v k) _ _ _ (YL v k) instTopologicalSpaceProd (fun u y => ((y.1 * inverseTransposeLocal u, y.2) : YL v k)) c2' (fun y => by simp [iTv_one])
    (fun u y => by simp [iTv_inv]) F hF
  filter_upwards [conj_ev e1, conj_ev e2] with z a1 a2
  exact ⟨fun κ m b₁ b₂ p q => a1 κ m (b₁, b₂, p, q), fun κ m b₁ b₂ p q => a2 κ m (b₁, b₂, p, q)⟩
theorem character_superdiag_eq_one_of_form_ne_zero_fst (hΔ : IsFourfoldUnipotentEquivariant b Δ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) {n t κ : LocalGL₅ v k} (hn : SymplecticTransfer.UniT n) (hκ : κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k))
    (hP : P1 F (t⁻¹ * n * t)) (y : LocalGL₅ v k) (h0 : Δ (fun a => F (bp (t * κ) y a)) ≠ 0) : (RankinSelbergTheory.ψb b v (SymplecticTransfer.supA n.val) : ℂ) = 1 := by
  have := eqO1 hΔ (lcc_comp_bp hF (t * κ) y) hn
  have e : (fun a : LocalGL₅ v k × LocalGL₅ v k => F (bp (t * κ) y (n⁻¹ * a.1, a.2))) = fun a => F (bp (t * κ) y a) := funext fun a => by
    have := hP κ hκ ((t * κ)⁻¹ * a.1 * inverseTransposeLocal y) ((t * κ)⁻¹ * a.2 * inverseTransposeLocal y) (eL _ k ᵥ* (t * κ).val) (eL _ k ᵥ* y.val)
    have e1 : (t * κ)⁻¹ * (n⁻¹ * a.1) * inverseTransposeLocal y = (κ⁻¹ * (t⁻¹ * n * t) * κ)⁻¹ * ((t * κ)⁻¹ * a.1 * inverseTransposeLocal y) := by group
    show F ((t * κ)⁻¹ * (n⁻¹ * a.1) * inverseTransposeLocal y, (t * κ)⁻¹ * a.2 * inverseTransposeLocal y, eL _ k ᵥ* (t * κ).val, eL _ k ᵥ* y.val) = _
    rw [e1]
    exact this
  rw [e] at this
  exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact this)).symm
theorem character_superdiag_eq_one_of_form_ne_zero_snd (hΔ : IsFourfoldUnipotentEquivariant b Δ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) {n t κ : LocalGL₅ v k} (hn : SymplecticTransfer.UniT n) (hκ : κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k))
    (hP : P2 F (t⁻¹ * n * t)) (x : LocalGL₅ v k) (h0 : Δ (fun a => F (bp x (t * κ) a)) ≠ 0) : (RankinSelbergTheory.ψb b v (SymplecticTransfer.supA n.val) : ℂ) = 1 := by
  have := form_mul_inverseTranspose_fst_eq_character_mul hΔ (lcc_comp_bp hF x (t * κ)) hn
  have e : (fun a : LocalGL₅ v k × LocalGL₅ v k => F (bp x (t * κ) (a.1 * inverseTransposeLocal n, a.2))) = fun a => F (bp x (t * κ) a) := funext fun a => by
    have := hP κ hκ (x⁻¹ * a.1 * inverseTransposeLocal (t * κ)) (x⁻¹ * a.2 * inverseTransposeLocal (t * κ)) (eL _ k ᵥ* x.val) (eL _ k ᵥ* (t * κ).val)
    have e0 : t * κ * (κ⁻¹ * (t⁻¹ * n * t) * κ) = n * (t * κ) := by group
    have e1 : x⁻¹ * (a.1 * inverseTransposeLocal n) * inverseTransposeLocal (t * κ) = x⁻¹ * a.1 * inverseTransposeLocal (t * κ) * inverseTransposeLocal (κ⁻¹ * (t⁻¹ * n * t) * κ) := by
      rw [mul_assoc (x⁻¹ * a.1) (inverseTransposeLocal (t * κ)), ← iTv_mul, e0, iTv_mul n]
      simp only [mul_assoc]
    show F (x⁻¹ * (a.1 * inverseTransposeLocal n) * inverseTransposeLocal (t * κ), x⁻¹ * a.2 * inverseTransposeLocal (t * κ), eL _ k ᵥ* x.val, eL _ k ᵥ* (t * κ).val) = _
    rw [e1]
    exact this
  rw [e] at this
  exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact this)).symm
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
section
variable {L : Type} [Field L]
theorem tr_apply (i j a b : Fin k) (c : L) : transvection i j c a b = (1 : Matrix (Fin k) (Fin k) L) a b + if i = a ∧ j = b then c else 0 := by
  simp [transvection, Matrix.add_apply, Matrix.single_apply]
theorem tr_diag {i j : Fin k} (h : i ≠ j) (c : L) (d : Fin k → L) (hd : ∀ i, d i ≠ 0) :
    transvection i j c * diagonal d = diagonal d * transvection i j (c * d j / d i) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, tr_apply, tr_apply]
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hab
    have := hd i
    simp only [one_apply_ne h, and_self, if_true, zero_add]
    field_simp
  · rw [if_neg hab, if_neg hab, add_zero]
    by_cases e : a = b
    · subst e; simp [mul_comm]
    · simp [one_apply_ne e]
theorem tr_low {i j a b : Fin k} (h : i < j) (hab : b ≤ a) (c : L) : transvection i j c a b = (1 : Matrix (Fin k) (Fin k) L) a b := by
  rw [tr_apply, if_neg, add_zero]
  rintro ⟨rfl, rfl⟩
  exact absurd hab (not_le.2 h)
theorem tr_off {i j a b : Fin k} (hab : a < b) (h : ¬(i = a ∧ j = b)) (c : L) : transvection i j c a b = 0 := by
  rw [tr_apply, if_neg h, add_zero, one_apply_ne hab.ne]
theorem tr_on {i j : Fin k} (h : i < j) (c : L) : transvection i j c i j = c := by
  rw [tr_apply, if_pos ⟨rfl, rfl⟩, one_apply_ne h.ne, zero_add]
end
def tv (i j : Fin k) (h : i ≠ j) (c : Fv K v) : LocalGL₅ v k :=
  ⟨transvection i j c, transvection i j (-c), (transvection_mul_transvection_same i j h c (-c)).trans (by simp),
    (transvection_mul_transvection_same i j h (-c) c).trans (by simp)⟩
theorem tv_val_eq_transvection₂ (i j : Fin k) (h : i ≠ j) (c : Fv K v) : (tv i j h c).val = transvection i j c := rfl
theorem cont_tr (i j : Fin k) : Continuous fun c : Fv K v => transvection i j c := by
  refine continuous_matrix fun a b => ?_
  simp only [transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> fun_prop
theorem continuous_transvectionUnit (i j : Fin k) (h : i ≠ j) : Continuous (tv (v := v) i j h) :=
  Units.continuous_iff.2 ⟨cont_tr i j, (cont_tr i j).comp continuous_neg⟩
theorem transvectionUnit_zero (i j : Fin k) (h : i ≠ j) : tv (v := v) i j h 0 = 1 := Units.ext (by simp [tv_val_eq_transvection₂])
theorem diagonal_inv_mul_transvectionUnit_mul_diagonal (i j : Fin k) (h : i ≠ j) (c : Fv K v) (τ : Fin k → (Fv K v)ˣ) :
    (SymplecticTransfer.dg τ)⁻¹ * tv i j h c * SymplecticTransfer.dg τ = tv i j h (c * (τ j).val / (τ i).val) := by
  have e : tv i j h c * SymplecticTransfer.dg τ = SymplecticTransfer.dg τ * tv i j h (c * (τ j).val / (τ i).val) := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, SymplecticTransfer.diagonalGL_val, tv_val_eq_transvection₂, tv_val_eq_transvection₂]
    exact tr_diag h c _ fun i => (τ i).ne_zero
  rw [mul_assoc, e, inv_mul_cancel_left]
theorem unitriangular_transvectionUnit {i j : Fin k} (h : i < j) (c : Fv K v) : SymplecticTransfer.UniT (tv i j h.ne c) := fun a b hab => tr_low h hab c
theorem superdiagSum_transvectionUnit {i j : Fin k} (h : i ⋖ j) (c : Fv K v) : SymplecticTransfer.supA (tv i j h.lt.ne c).val = c := by
  unfold SymplecticTransfer.supA
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [if_pos h, tv_val_eq_transvection₂]
    exact tr_on h.lt c
  · intro b _ hb
    split_ifs with hc
    · rw [tv_val_eq_transvection₂]
      exact tr_off hc.lt (fun e => hb e.2.symm) c
    · rfl
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hc
    · rw [tv_val_eq_transvection₂]
      exact tr_off hc.lt (fun e => ha e.1.symm) c
    · rfl
  · simp
theorem exists_c0 : ∃ c₀ : Fv K v, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v c₀ ≠ 1 := AddChar.ne_one_iff.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
theorem signedCharacter_ne_one {b : Bool} {c : Fv K v} (h : LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v c ≠ 1) : (RankinSelbergTheory.ψb b v c : ℂ) ≠ 1 := by
  intro e
  have e' : RankinSelbergTheory.ψb b v c = 1 := Circle.ext (by simpa using e)
  cases b
  · simp only [RankinSelbergTheory.ψb, Bool.false_eq_true, if_false, AddChar.inv_apply'] at e'
    exact h (by simpa using e')
  · simp only [RankinSelbergTheory.ψb, if_true] at e'
    exact h e'
theorem nm (m : ℤ) : ‖((SymplecticTransfer.unif v ^ m : (Fv K v)ˣ)).val‖ = SymplecticTransfer.qv v ^ (-m) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, SymplecticTransfer.norm_unif, _root_.inv_zpow']
variable {b : Bool} {Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ}
theorem exists_sub_le_of_ne_zero_bp (hΔ : IsFourfoldUnipotentEquivariant b Δ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : ∃ B : ℕ, ∀ (i j : Fin k), i ⋖ j → ∀ μ, ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k),
    (∀ y, Δ (fun a => F (bp (SymplecticTransfer.tμ k v μ * κ) y a)) ≠ 0 → μ j - μ i ≤ B) ∧
    (∀ x, Δ (fun a => F (bp x (SymplecticTransfer.tμ k v μ * κ) a)) ≠ 0 → μ j - μ i ≤ B) := by
  have ev : ∀ᶠ c in 𝓝 (0 : Fv K v), ∀ i j : Fin k, ∀ h : i ≠ j, P1 F (tv i j h c) ∧ P2 F (tv i j h c) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun c h' => absurd h h'
    · have t : Tendsto (tv (v := v) i j h) (𝓝 0) (𝓝 1) := (continuous_transvectionUnit i j h).tendsto' 0 1 (transvectionUnit_zero i j h)
      exact (t.eventually (P_ev hF)).mono fun c hc _ => hc
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨c₀, hc⟩ := exists_c0 (v := v)
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (‖c₀‖ / δ) (SymplecticTransfer.one_lt_residueCard₇ v)
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have small : ∀ (i j : Fin k) (μ : Fin k → ℤ), (B : ℤ) < μ j - μ i →
      dist (c₀ * (SymplecticTransfer.unif v ^ μ j : (Fv K v)ˣ).val / (SymplecticTransfer.unif v ^ μ i : (Fv K v)ˣ).val) 0 < δ := fun i j μ h => by
    rw [dist_zero_right, norm_div, norm_mul, nm, nm, div_lt_iff₀ (zpow_pos q0 _)]
    have a1 : SymplecticTransfer.qv v ^ (B : ℤ) ≤ SymplecticTransfer.qv v ^ (μ j - μ i) := zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le h.le
    rw [zpow_natCast] at a1
    have a2 : ‖c₀‖ < δ * SymplecticTransfer.qv v ^ (μ j - μ i) := by
      have := hB.trans_le a1
      rwa [div_lt_iff₀ δ0, mul_comm] at this
    have a3 : SymplecticTransfer.qv v ^ (-μ j) * SymplecticTransfer.qv v ^ (μ j - μ i) = SymplecticTransfer.qv v ^ (-μ i) := by
      rw [← zpow_add₀ q0.ne']; congr 1; ring
    calc ‖c₀‖ * SymplecticTransfer.qv v ^ (-μ j) < δ * SymplecticTransfer.qv v ^ (μ j - μ i) * SymplecticTransfer.qv v ^ (-μ j) := mul_lt_mul_of_pos_right a2 (zpow_pos q0 _)
      _ = δ * SymplecticTransfer.qv v ^ (-μ i) := by rw [← a3]; ring
  have zc : ∀ (i j : Fin k) (hij : i ⋖ j) (μ : Fin k → ℤ), (SymplecticTransfer.tμ k v μ)⁻¹ * tv i j hij.lt.ne c₀ * SymplecticTransfer.tμ k v μ =
      tv i j hij.lt.ne (c₀ * (SymplecticTransfer.unif v ^ μ j : (Fv K v)ˣ).val / (SymplecticTransfer.unif v ^ μ i : (Fv K v)ˣ).val) :=
    fun i j hij μ => diagonal_inv_mul_transvectionUnit_mul_diagonal i j _ c₀ fun l => SymplecticTransfer.unif v ^ μ l
  refine ⟨B, fun i j hij μ κ hκ => ⟨fun y h0 => ?_, fun x h0 => ?_⟩⟩
  · by_contra hlt
    have P' := hδ (small i j μ (not_le.1 hlt)) i j hij.lt.ne
    rw [← zc i j hij μ] at P'
    have := character_superdiag_eq_one_of_form_ne_zero_fst hΔ hF (unitriangular_transvectionUnit hij.lt c₀) hκ P'.1 y h0
    rw [superdiagSum_transvectionUnit hij] at this
    exact signedCharacter_ne_one hc this
  · by_contra hlt
    have P' := hδ (small i j μ (not_le.1 hlt)) i j hij.lt.ne
    rw [← zc i j hij μ] at P'
    have := character_superdiag_eq_one_of_form_ne_zero_snd hΔ hF (unitriangular_transvectionUnit hij.lt c₀) hκ P'.2 x h0
    rw [superdiagSum_transvectionUnit hij] at this
    exact signedCharacter_ne_one hc this
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace IwasawaSumMonomialIntegral
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
def w (v : Pl K) (μ : Fin n → ℤ) : ℂ := (((SymplecticTransfer.δnh v μ ^ 2)⁻¹ : ℝ) : ℂ)
def sn (μ : Fin j → ℤ) (m : ℤ) : Fin (j + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) μ m
theorem sn_castSucc (μ : Fin j → ℤ) (m : ℤ) (i : Fin j) : sn μ m i.castSucc = μ i := by simp [sn]
theorem sn_last_eq (μ : Fin j → ℤ) (m : ℤ) : sn μ m (Fin.last j) = m := by simp [sn]
theorem sn_injective (m : ℤ) : Function.Injective fun μ : Fin j → ℤ => sn μ m := fun a b h => funext fun i => by
  have := congrFun h i.castSucc
  simpa [sn_castSucc] using this
theorem exists_sn_eq_of_last {μ : Fin (j + 1) → ℤ} {m : ℤ} (h : μ (Fin.last j) = m) : ∃ a, sn a m = μ :=
  ⟨Fin.init μ, by rw [sn, ← h]; exact Fin.snoc_init_self μ⟩
theorem intN_eq_tsum_of_right_invariant {f : GLv (Fin n) v → ℂ} (h : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ x, f (x * k) = f x) :
    intN f = ∑' μ : Fin n → ℤ, w v μ * f (SymplecticTransfer.tμ n v μ) := by
  unfold intN
  congr 1; funext μ
  have : ∀ k : SymplecticTransfer.IntegralGLSubgroup v (Fin n), f (SymplecticTransfer.tμ n v μ * k.1) = f (SymplecticTransfer.tμ n v μ) := fun k => h _ k.2 _
  simp only [this]
  have _i : IsProbabilityMeasure (SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) Set.univ) := SymplecticTransfer.haarN_univ_prob
  simp [w]
theorem q0 : SymplecticTransfer.qv v ≠ 0 := (SymplecticTransfer.residueCard_pos₃ v).ne'
theorem t_val (μ : Fin n → ℤ) : (SymplecticTransfer.tμ n v μ).val = diagonal fun i => ((SymplecticTransfer.unif v ^ μ i : (Fv K v)ˣ)).val := rfl
theorem nd (μ : Fin n → ℤ) : ‖(SymplecticTransfer.tμ n v μ).val.det‖ = SymplecticTransfer.qv v ^ (-∑ i, μ i) := by
  rw [t_val, det_diagonal, norm_prod]
  simp only [SmoothVectorCosetAverage.nm]
  have : ∀ s : Finset (Fin n), ∏ i ∈ s, SymplecticTransfer.qv v ^ (-μ i) = SymplecticTransfer.qv v ^ (-∑ i ∈ s, μ i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_add, zpow_add₀ q0]
  exact this _
theorem nd0 (μ : Fin n → ℤ) : ‖(SymplecticTransfer.tμ n v μ).val.det‖ ≠ 0 := by
  rw [nd]; exact zpow_ne_zero _ q0
theorem auxiliarySquare (μ : Fin j → ℤ) (m : ℤ) : SymplecticTransfer.δnh v (sn μ m) ^ 2 =
    SymplecticTransfer.δnh v μ ^ 2 * ‖(SymplecticTransfer.tμ j v μ).val.det‖ * SymplecticTransfer.qv v ^ ((j : ℤ) * m) := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.auxiliarySquare, LocalHarmonicAnalysis.MirabolicRankinSelberg.auxiliarySquare, nd, ← zpow_add₀ q0, ← zpow_add₀ q0, Fin.sum_univ_castSucc]
  simp only [sn_castSucc, sn_last_eq]
  congr 1
  have : ∑ i : Fin j, (((j + 1 : ℕ) : ℤ) - 1 - 2 * ((i.castSucc : Fin (j + 1)) : ℕ)) * μ i =
      ∑ i : Fin j, ((j : ℤ) - 1 - 2 * (i : ℕ)) * μ i + ∑ i, μ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  rw [this]
  simp; ring
theorem snoc_eq_ext_add_single (μ : Fin j → ℤ) (m : ℤ) : sn μ m = LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (j + 1) μ + Pi.single (Fin.last j) m := by
  funext a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp [sn_last_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
  · simp [sn_castSucc, LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
theorem t_sn (μ : Fin j → ℤ) (m : ℤ) : SymplecticTransfer.tμ (j + 1) v (sn μ m) =
    LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ (SymplecticTransfer.tμ j v μ) * SymplecticTransfer.tμ (j + 1) v (Pi.single (Fin.last j) m) := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_t]
  refine Units.ext ?_
  rw [Units.val_mul, t_val, t_val, t_val, diagonal_mul_diagonal, snoc_eq_ext_add_single]
  congr 1; funext a
  rw [Pi.add_apply, _root_.zpow_add, Units.val_mul]
theorem t0 (μ : Fin j → ℤ) : SymplecticTransfer.tμ (j + 1) v (sn μ 0) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ (SymplecticTransfer.tμ j v μ) := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_t, snoc_eq_ext_add_single]; simp
theorem t_comm (m : ℤ) (k : GLv (Fin j) v) : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ k * SymplecticTransfer.tμ (j + 1) v (Pi.single (Fin.last j) m) =
    SymplecticTransfer.tμ (j + 1) v (Pi.single (Fin.last j) m) * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ k := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, t_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val]
  refine Matrix.ext fun a b => ?_
  rw [mul_diagonal, diagonal_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  have s0 : ∀ a : Fin (j + 1), a.val < j → Pi.single (M := fun _ => ℤ) (Fin.last j) m a = 0 := fun a h =>
    Pi.single_eq_of_ne (fun e => by simp [e] at h) _
  split_ifs with h
  · rw [s0 a h.1, s0 b h.2]; simp
  · by_cases e : a = b
    · subst e; exact mul_comm _ _
    · simp [one_apply_ne e]
theorem weight_snoc (a : Fin j → ℤ) (m : ℤ) : w v (sn a m) =
    w v a * ((‖(SymplecticTransfer.tμ j v a).val.det‖⁻¹ * (SymplecticTransfer.qv v ^ ((j : ℤ) * m))⁻¹ : ℝ) : ℂ) := by
  unfold w
  rw [auxiliarySquare, ← Complex.ofReal_mul]
  congr 1
  rw [mul_inv, mul_inv, mul_assoc]
theorem alg (W z : ℂ) {A B Q : ℝ} (hB : B ≠ 0) (hQ : Q ≠ 0) :
    W * ((B⁻¹ * Q⁻¹ : ℝ) : ℂ) * (((A * B * Q : ℝ) : ℂ) * z) = (A : ℂ) * (W * z) := by
  have h1 : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  have h2 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  push_cast; field_simp
theorem mul_ofReal_inv_mul_cancel_scalar (W z : ℂ) {B : ℝ} (hB : B ≠ 0) : W * ((B⁻¹ * ((1 : ℝ))⁻¹ : ℝ) : ℂ) * ((B : ℂ) * z) = W * z := by
  have h1 : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  push_cast; field_simp
theorem dbl {J : GLv (Fin n) v → GLv (Fin n) v → ℂ}
    (h : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ x y, J (x * k) y = J x y ∧ J x (y * k) = J x y) :
    (intN fun x => intN fun y => J x y) = ∑' a, w v a * ∑' b, w v b * J (SymplecticTransfer.tμ n v a) (SymplecticTransfer.tμ n v b) := by
  rw [intN_eq_tsum_of_right_invariant fun k hk x => congrArg intN (funext fun y => (h k hk x y).1)]
  congr 1; funext a; congr 1
  exact intN_eq_tsum_of_right_invariant fun k hk y => (h k hk _ y).2
theorem norm_det_localGL_ne_zero (x : GLv (Fin n) v) : ‖x.val.det‖ ≠ 0 :=
  norm_ne_zero_iff.2 (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit))
end IwasawaSumMonomialIntegral
open IwasawaSumMonomialIntegral in
theorem IwasawaSumMonomialIntegral.smoothVectors_aux_statement : JrE := by
  intro K _ _ v j I I' m hK hs hE
  have nz : ∀ x y : GLv (Fin j) v, ((‖x.val.det‖ * ‖y.val.det‖ * SymplecticTransfer.qv v ^ ((j : ℤ) * m) : ℝ) : ℂ) ≠ 0 := fun x y => by
    exact_mod_cast mul_ne_zero (mul_ne_zero (norm_det_localGL_ne_zero x) (norm_det_localGL_ne_zero y)) (zpow_ne_zero _ q0)
  have h1 : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j), ∀ x y, I' (x * k) y = I' x y := fun k hk x y => by
    have a := hE (x * k) y
    rw [map_mul, (hK _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K _ hk) _ _).1, hE x y, SmoothVectorCosetAverage.norm_det_mul₂, SymplecticTransfer.norm_det_integralGLSubgroup hk, mul_one] at a
    exact (mul_left_cancel₀ (nz x y) a).symm
  have h2 : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j), ∀ x y, I' x (y * k) = I' x y := fun k hk x y => by
    have a := hE x (y * k)
    rw [map_mul, mul_assoc, t_comm, ← mul_assoc, (hK _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K _ hk) _ _).2, hE x y, SmoothVectorCosetAverage.norm_det_mul₂,
      SymplecticTransfer.norm_det_integralGLSubgroup hk, mul_one] at a
    exact (mul_left_cancel₀ (nz x y) a).symm
  have key : ∀ a : Fin j → ℤ, (∑' b, w v b * I (SymplecticTransfer.tμ _ v (sn a 0)) (SymplecticTransfer.tμ _ v b)) =
      (‖(SymplecticTransfer.tμ j v a).val.det‖ : ℂ) * ∑' b, w v b * I' (SymplecticTransfer.tμ _ v a) (SymplecticTransfer.tμ _ v b) := fun a => by
    rw [← (sn_injective m).tsum_eq (f := fun b => w v b * I (SymplecticTransfer.tμ _ v (sn a 0)) (SymplecticTransfer.tμ _ v b)), ← tsum_mul_left]
    · congr 1; funext b
      rw [t0 a, t_sn b m, hE, weight_snoc]
      exact alg _ _ (nd0 b) (zpow_ne_zero _ q0)
    · intro b hb
      exact exists_sn_eq_of_last (hs _ _ (right_ne_zero_of_mul hb)).2
  rw [dbl hK, dbl fun k hk x y => ⟨h1 k hk x y, h2 k hk x y⟩]
  rw [← (sn_injective 0).tsum_eq (f := fun a => w v a * ∑' b, w v b * I (SymplecticTransfer.tμ _ v a) (SymplecticTransfer.tμ _ v b))]
  · congr 1; funext a
    rw [key, weight_snoc]
    simp only [mul_zero, zpow_zero]
    exact mul_ofReal_inv_mul_cancel_scalar _ _ (nd0 a)
  · intro a ha
    have : ∃ b, I (SymplecticTransfer.tμ _ v a) (SymplecticTransfer.tμ _ v b) ≠ 0 := by
      by_contra c
      simp only [not_exists, not_not] at c
      exact ha (by simp [c])
    obtain ⟨b, hb⟩ := this
    exact exists_sn_eq_of_last (hs _ _ hb).1
end CyclicBaseChange.E
end
end
