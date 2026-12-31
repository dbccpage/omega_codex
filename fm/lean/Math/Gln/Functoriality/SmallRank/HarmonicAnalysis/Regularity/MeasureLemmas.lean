import Mathlib.MeasureTheory.Integral.Marginal
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Periodisation
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Smoothing
section
open MeasureTheory Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolynomialHeightBounds₂
theorem marg {ι X : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν] (o : X)
    (f : (ι → X) → ℝ≥0∞) (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (H : ∀ i y, y i = o → f y ≤ c * ∫⁻ x, f (Function.update y i x) ∂ν) :
    f (fun _ => o) ≤ c ^ Fintype.card ι * ∫⁻ x, f x ∂Measure.pi fun _ : ι => ν := by
  have key : ∀ s : Finset ι, ∀ y : ι → X, (∀ i ∈ s, y i = o) →
      f y ≤ c ^ s.card * (∫⋯∫⁻_s, f ∂fun _ => ν) y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y _
      simp [lmarginal_empty]
    | insert i s hi ih =>
      intro y hy
      refine (ih y fun j hj => hy j (Finset.mem_insert_of_mem hj)).trans ?_
      rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
      gcongr
      rw [lmarginal_insert' _ hf hi]
      simp only [lmarginal]
      rw [← lintegral_const_mul' _ _ hc]
      refine lintegral_mono fun z => H i _ ?_
      simp only [Function.updateFinset_def]
      rw [dif_neg hi]
      exact hy i (Finset.mem_insert_self _ _)
  have := key Finset.univ (fun _ => o) (by simp)
  rwa [lmarginal_univ, Finset.card_univ] at this
theorem unfold {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] {Γ : Subgroup H} [Countable Γ] {μ : Measure H}
    [μ.IsMulLeftInvariant] {D : Set H} (hD : IsFundamentalDomain Γ D μ) {A : Set H} (hA : MeasurableSet A)
    (S W : H → ℝ≥0∞) (hW : Measurable W) {Nc B : ℝ≥0∞} (hS : ∀ γ ∈ Γ, ∀ b, S (γ * b) = S b)
    (hc : ∀ b, {γ : Γ | γ.1 * b ∈ A}.Finite ∧ (({γ : Γ | γ.1 * b ∈ A}.ncard : ℕ) : ℝ≥0∞) ≤ Nc)
    (hb : ∀ γ ∈ Γ, ∀ b, γ * b ∈ A → S b ≤ B * W b) :
    ∫⁻ b in A, S b ∂μ ≤ Nc * (B * ∫⁻ b in D, W b ∂μ) := by
  have m1 : ∀ γ : Γ, Measurable fun x : H => A.indicator (1 : H → ℝ≥0∞) (γ.1 * x) * (B * W x) := fun γ =>
    ((measurable_one.indicator hA).comp (measurable_const_mul _)).mul (hW.const_mul B)
  calc ∫⁻ b in A, S b ∂μ = ∫⁻ b, A.indicator S b ∂μ := (lintegral_indicator hA _).symm
    _ = ∑' γ : Γ, ∫⁻ x in D, A.indicator S (γ • x) ∂μ := hD.lintegral_eq_tsum'' _
    _ ≤ ∑' γ : Γ, ∫⁻ x in D, A.indicator (1 : H → ℝ≥0∞) (γ.1 * x) * (B * W x) ∂μ :=
        ENNReal.tsum_le_tsum fun γ => lintegral_mono fun x => by
          show A.indicator S (γ.1 * x) ≤ _
          by_cases h : γ.1 * x ∈ A
          · rw [indicator_of_mem h, indicator_of_mem h, hS _ γ.2, Pi.one_apply, one_mul]
            exact hb _ γ.2 x h
          · rw [indicator_of_notMem h]; exact zero_le
    _ = ∫⁻ x in D, ∑' γ : Γ, A.indicator (1 : H → ℝ≥0∞) (γ.1 * x) * (B * W x) ∂μ :=
        (lintegral_tsum fun γ => (m1 γ).aemeasurable).symm
    _ ≤ ∫⁻ x in D, Nc * (B * W x) ∂μ := lintegral_mono fun x => by
        rw [ENNReal.tsum_mul_right]
        refine mul_le_mul_left ?_ _
        obtain ⟨hf, hn⟩ := hc x
        rw [tsum_eq_sum (s := hf.toFinset) fun γ hγ => indicator_of_notMem (by simpa using hγ) _]
        refine le_trans (le_of_eq ?_) hn
        rw [ncard_eq_toFinset_card _ hf, Finset.sum_congr rfl fun γ hγ =>
          indicator_of_mem (by simpa using hγ) (1 : H → ℝ≥0∞)]
        simp
    _ = Nc * (B * ∫⁻ b in D, W b ∂μ) := by
        rw [lintegral_const_mul _ (hW.const_mul B), lintegral_const_mul _ hW]
section ten
variable {X Y H : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
theorem transfer (π : Measure X) [π.IsHaarMeasure] (lam : Measure Y) [lam.IsHaarMeasure] (ν : Measure H)
    [ν.IsHaarMeasure] (τ : X × Y ≃ₜ* H) : ∃ r : ℝ≥0∞, r ≠ ⊤ ∧ ∀ (g : H → ℝ≥0∞) (P : Set X) (T : Set Y),
      Measurable g → MeasurableSet P → MeasurableSet T →
      ∫⁻ x in P, ∫⁻ y in T, g (τ (x, y)) ∂lam ∂π ≤ r * ∫⁻ z in τ '' (P ×ˢ T), g z ∂ν := by
  have hQ : (Measure.map τ (π.prod lam)).IsHaarMeasure := τ.isHaarMeasure_map (π.prod lam)
  set Q := Measure.map τ (π.prod lam) with hQd
  set r := Measure.haarScalarFactor Q ν
  have er : Q = r • ν := Measure.isMulLeftInvariant_eq_smul Q ν
  refine ⟨r, ENNReal.coe_ne_top, fun g P T hg hP hT => le_of_eq ?_⟩
  have mτ : Measurable τ := τ.continuous.measurable
  have mi : MeasurableSet (τ '' (P ×ˢ T)) := τ.toHomeomorph.measurableEmbedding.measurableSet_image.2 (hP.prod hT)
  have e1 : ∫⁻ z in τ '' (P ×ˢ T), g z ∂Q = ∫⁻ w in P ×ˢ T, g (τ w) ∂(π.prod lam) := by
    rw [hQd, setLIntegral_map mi hg mτ, preimage_image_eq _ τ.injective]
  have e2 : ∫⁻ z in τ '' (P ×ˢ T), g z ∂Q = r * ∫⁻ z in τ '' (P ×ˢ T), g z ∂ν := by
    rw [er, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  rw [← e2, e1, ← Measure.prod_restrict, lintegral_prod (fun w => g (τ w)) (hg.comp mτ).aemeasurable]
end ten
end UnitaryTraceFormula.PolynomialHeightBounds₂
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S.PolynomialHeightBounds₂
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def S1 {d : LatticeDatumChoices E n} {P : Type} [Fintype P] (G : d.g.H → P → ℂ) (a : d.g.H) : ℝ≥0∞ := ∑ p, ‖G a p‖ₑ
theorem le_S1 {d : LatticeDatumChoices E n} {P : Type} [Fintype P] (G : d.g.H → P → ℂ) (a : d.g.H) (p : P) : ‖G a p‖ₑ ≤ S1 G a :=
  Finset.single_le_sum (f := fun p => ‖G a p‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ p)
theorem place {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (d : LatticeDatumChoices E n)
    (μ : Measure (GC (n + 1))) (i : (A0 E n).I) {w : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B : GC (n + 1) → CochainMatrix (n + 1) (δ i)}
    (hB : Ker w B) {x0 : ℂ} (hx : x0 ≠ 0) (G : d.g.H → IxC E n δ → ℂ)
    (eig : ∀ a p, placeKernelPointwise d μ i B G a p = x0 * G a p) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ a, S1 G a ≤ c * ∫⁻ x in tsupport B, S1 G (a * jP d i x) ∂μ := by
  have hb : ∀ P Q, ∃ C : ℝ, ∀ x, ‖B x P Q‖ ≤ C := fun P Q =>
    (hB.cs.comp_left (g := fun M : CochainMatrix (n + 1) (δ i) => M P Q) rfl).exists_bound_of_continuous (BumpSmoothing.ker_cont hB P Q)
  choose C hC using hb
  obtain ⟨b, hb⟩ := Finite.exists_le (fun PQ : CochainIndex (n + 1) (δ i) × CochainIndex (n + 1) (δ i) => C PQ.1 PQ.2)
  have hb' : ∀ x P Q, ‖B x P Q‖ₑ ≤ ENNReal.ofReal b := fun x P Q => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hC P Q x).trans (hb (P, Q)))
  set nI : ℝ≥0∞ := (Fintype.card (CochainIndex (n + 1) (δ i)) : ℝ≥0∞)
  set c1 : ℝ≥0∞ := nI * ENNReal.ofReal b
  have c1t : c1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have cl : MeasurableSet (tsupport B) := (isClosed_tsupport B).measurableSet
  have step : ∀ a p, ‖G a p‖ₑ ≤ ‖x0‖ₑ⁻¹ * (c1 * ∫⁻ x in tsupport B, S1 G (a * jP d i x) ∂μ) := fun a p => by
    have e : G a p = x0⁻¹ * placeKernelPointwise d μ i B G a p := by rw [eig, inv_mul_cancel_left₀ hx]
    conv_lhs => rw [e, enorm_mul, enorm_inv hx]
    gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_indicator cl, ← lintegral_const_mul' _ _ c1t]
    refine lintegral_mono fun x => ?_
    by_cases h : x ∈ tsupport B
    · rw [indicator_of_mem h]
      refine (enorm_sum_le _ _).trans ?_
      calc _ ≤ ∑ q : CochainIndex (n + 1) (δ i), ENNReal.ofReal b * S1 G (a * jP d i x) :=
            Finset.sum_le_sum fun q _ => by
              rw [enorm_mul]
              exact mul_le_mul' (hb' _ _ _) (le_S1 G _ _)
        _ = c1 * S1 G (a * jP d i x) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    · have : B x = 0 := image_eq_zero_of_notMem_tsupport h
      simp [this]
  refine ⟨(Fintype.card (IxC E n δ) : ℝ≥0∞) * (‖x0‖ₑ⁻¹ * c1), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (enorm_ne_zero.2 hx)) c1t), fun a => ?_⟩
  calc S1 G a ≤ ∑ _p : IxC E n δ, ‖x0‖ₑ⁻¹ * (c1 * ∫⁻ x in tsupport B, S1 G (a * jP d i x) ∂μ) :=
        Finset.sum_le_sum fun p _ => step a p
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [mul_assoc]
theorem tauH_update_eq_mul_jP (d : LatticeDatumChoices E n) {m : ℕ} (e : Fin m ≃ (A0 E n).I) (y : Fin m → GC (n + 1)) (k : Fin m) (hy : y k = 1)
    (x : GC (n + 1)) : PlacewiseFubini.placesProdFiniteEquiv d e (Function.update y k x, 1) = PlacewiseFubini.placesProdFiniteEquiv d e (y, 1) * jP d (e k) x := by
  apply d.g.e.injective
  rw [map_mul]
  show d.g.e (d.g.e.symm (PlacewiseFubini.rr e (Function.update y k x), 1)) = d.g.e (d.g.e.symm (PlacewiseFubini.rr e y, 1)) *
    d.g.e (d.g.e.symm (Pi.mulSingle (e k) x, 1))
  rw [d.g.e.apply_symm_apply, d.g.e.apply_symm_apply, d.g.e.apply_symm_apply]
  refine Prod.ext ?_ (by simp)
  funext i
  show Function.update y k x (e.symm i) = y (e.symm i) * (Pi.mulSingle (e k) x : (A0 E n).ArchimedeanGLProduct) i
  by_cases h : i = e k
  · subst h
    simp [hy]
  · have h' : e.symm i ≠ k := fun c => h (by rw [← c]; simp)
    rw [Function.update_of_ne h', Pi.mulSingle_eq_of_ne h, mul_one]
theorem tau_j2 (d : LatticeDatumChoices E n) {m : ℕ} (e : Fin m ≃ (A0 E n).I) (u : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) :
    PlacewiseFubini.placesProdFiniteEquiv d e (1, u) = d.g.j2 u := rfl
end S.PolynomialHeightBounds₂
end TwistedTraceFormula
end
end
section
open scoped Topology
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.TruncatedKernelOperator
section grp
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
theorem ae_mul_right_of_ae {P : H → Prop} (h : ∀ᵐ a ∂μ, P a) (g : H) : ∀ᵐ a ∂μ, P (a * g) :=
  (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae h
theorem ae_lt {P : H → Prop} (h : ∀ᵐ a ∂μ, P a) (g : H) : ∀ᵐ a ∂μ, P (g * a) :=
  (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae h
theorem ae_ae {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] {t : X → H} (ht : Measurable t)
    {P : H → Prop} (h : ∀ᵐ a ∂μ, P a) : ∀ᵐ a ∂μ, ∀ᵐ x ∂ν, P (a * t x) := by
  have hN : μ (toMeasurable μ {a | ¬ P a}) = 0 := by rw [measure_toMeasurable]; exact h
  have hm : MeasurableSet (toMeasurable μ {a | ¬ P a}) := measurableSet_toMeasurable _ _
  have hq : ∀ᵐ a ∂μ, a ∉ toMeasurable μ {a | ¬ P a} := measure_eq_zero_iff_ae_notMem.1 hN
  have key : ∀ᵐ a ∂μ, ∀ᵐ x ∂ν, a * t x ∉ toMeasurable μ {a | ¬ P a} := by
    rw [Measure.ae_ae_comm]
    · exact ae_of_all _ fun x => ae_mul_right_of_ae μ hq (t x)
    · exact ((measurable_fst.mul (ht.comp measurable_snd)) hm).compl
  filter_upwards [key] with a ha
  filter_upwards [ha] with x hx
  by_contra hp
  exact hx (subset_toMeasurable _ _ hp)
theorem ev {ι : Type} {f g : H → ι → ℂ} (hf : ∀ p, Continuous fun a => f a p) (hg : ∀ p, Continuous fun a => g a p)
    (h : ∀ᵐ a ∂μ, ∀ p, f a p = g a p) (a : H) (p : ι) : f a p = g a p := by
  have : f = g := (Continuous.ae_eq_iff_eq μ (continuous_pi hf) (continuous_pi hg)).1
    (h.mono fun a ha => funext ha)
  rw [this]
end grp
theorem cont_int {X T : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] [TopologicalSpace T] {f : T → X → ℂ} {k : Set X} (hk : IsCompact k)
    (hf : Continuous (Function.uncurry f)) (h0 : ∀ a x, x ∉ k → f a x = 0) : Continuous fun a => ∫ x, f a x ∂ν := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support hk hf.continuousOn (fun p x _ => h0 p x)
end TwistedTraceFormula.TruncatedKernelOperator
end
end
section
open scoped Topology
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.TruncatedKernelOperator
abbrev CoordinateContinuousEnd (ι : Type) [Fintype ι] : Type := (ι → ℂ) →L[ℂ] (ι → ℂ)
section step
variable {T A B ι : Type} [Fintype ι] [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]
  (α : Measure A) (β : Measure B) [SFinite α] [SFinite β]
theorem stronglyMeasurable_clm_apply {f : T → CoordinateContinuousEnd ι} {v : T → ι → ℂ} (hf : StronglyMeasurable f) (hv : StronglyMeasurable v) :
    StronglyMeasurable fun x => f x (v x) :=
  (continuous_fst.clm_apply continuous_snd :
    Continuous fun p : CoordinateContinuousEnd ι × (ι → ℂ) => p.1 p.2).comp_stronglyMeasurable (hf.prodMk hv)
theorem step {l : A → CoordinateContinuousEnd ι} (hl : StronglyMeasurable l) {g : A × B → ι → ℂ} (hg : StronglyMeasurable g)
    (hi : Integrable (fun z => ‖l z.1‖ * ‖g z‖) (α.prod β)) :
    Integrable (fun x => l x (∫ y, g (x, y) ∂β)) α ∧
      ∫ x, l x (∫ y, g (x, y) ∂β) ∂α = ∫ z, l z.1 (g z) ∂(α.prod β) := by
  have hm : StronglyMeasurable fun z : A × B => l z.1 (g z) :=
    stronglyMeasurable_clm_apply (hl.comp_measurable measurable_fst) hg
  have h1 : Integrable (fun z : A × B => l z.1 (g z)) (α.prod β) :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => (l z.1).le_opNorm _)
  have h2 : ∀ᵐ x ∂α, l x (∫ y, g (x, y) ∂β) = ∫ y, l x (g (x, y)) ∂β := by
    filter_upwards [hi.prod_right_ae] with x hx
    by_cases h0 : l x = 0
    · simp [h0]
    · have h4 : Integrable (fun y => g (x, y)) β := by
        have h3 := hx.const_mul (‖l x‖⁻¹)
        refine h3.mono' (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]
      exact ((l x).integral_comp_comm h4).symm
  exact ⟨(h1.integral_prod_left).congr (h2.mono fun _ h => h.symm),
    (integral_congr_ae h2).trans (integral_prod _ h1).symm⟩
end step
section chain
variable {X H ι : Type} [Fintype ι] [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [SigmaFinite ν] [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
def mm : ∀ r : ℕ, (Fin r → X → H) → (Fin r → X) → H
  | 0, _, _ => 1
  | r + 1, t, x => t 0 (x 0) * mm r (Fin.tail t) (Fin.tail x)
def IteratedOperatorProduct : ∀ r : ℕ, (Fin r → X → CoordinateContinuousEnd ι) → (Fin r → X) → CoordinateContinuousEnd ι
  | 0, _, _ => 1
  | r + 1, L, x => L 0 (x 0) * IteratedOperatorProduct r (Fin.tail L) (Fin.tail x)
def bb : ∀ r : ℕ, (Fin r → X → CoordinateContinuousEnd ι) → (Fin r → X) → ℝ
  | 0, _, _ => 1
  | r + 1, L, x => ‖L 0 (x 0)‖ * bb r (Fin.tail L) (Fin.tail x)
def opT (t : X → H) (L : X → CoordinateContinuousEnd ι) (Φ : H → ι → ℂ) (a : H) (p : ι) : ℂ := ∫ x, L x (Φ (a * t x)) p ∂ν
def ch : ∀ r : ℕ, (Fin r → X → H) → (Fin r → X → CoordinateContinuousEnd ι) → (H → ι → ℂ) → H → ι → ℂ
  | 0, _, _, Φ => Φ
  | r + 1, t, L, Φ => opT ν (t 0) (L 0) (ch r (Fin.tail t) (Fin.tail L) Φ)
theorem measurable_mm : ∀ (r : ℕ) (t : Fin r → X → H), (∀ k, Measurable (t k)) → Measurable (mm r t)
  | 0, _, _ => measurable_const
  | r + 1, t, h => ((h 0).comp (measurable_pi_apply 0)).mul
      ((measurable_mm r (Fin.tail t) fun k => h _).comp (CompatibilityTheory.measurable_pi_lambda _ fun k => measurable_pi_apply _))
theorem continuous_Kp : ∀ (r : ℕ) (L : Fin r → X → CoordinateContinuousEnd ι), (∀ k, Continuous (L k)) → Continuous (IteratedOperatorProduct r L)
  | 0, _, _ => continuous_const
  | r + 1, L, h => ((h 0).comp (continuous_apply 0)).mul
      ((continuous_Kp r (Fin.tail L) fun k => h _).comp (continuous_pi fun k => continuous_apply _))
theorem continuous_norm_prod_bound : ∀ (r : ℕ) (L : Fin r → X → CoordinateContinuousEnd ι), (∀ k, Continuous (L k)) → Continuous (bb r L)
  | 0, _, _ => continuous_const
  | r + 1, L, h => ((h 0).comp (continuous_apply 0)).norm.mul
      ((continuous_norm_prod_bound r (Fin.tail L) fun k => h _).comp (continuous_pi fun k => continuous_apply _))
theorem bb_nonneg₂ : ∀ (r : ℕ) (L : Fin r → X → CoordinateContinuousEnd ι) (x), 0 ≤ bb r L x
  | 0, _, _ => zero_le_one
  | r + 1, L, x => mul_nonneg (norm_nonneg _) (bb_nonneg₂ r _ _)
theorem norm_kernelProduct_le : ∀ (r : ℕ) (L : Fin r → X → CoordinateContinuousEnd ι) (x), ‖IteratedOperatorProduct r L x‖ ≤ bb r L x
  | 0, _, _ => ContinuousLinearMap.norm_id_le
  | r + 1, L, x => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_kernelProduct_le r _ _) (norm_nonneg _))
theorem norm_prod_bound_eq_zero : ∀ (r : ℕ) (L : Fin r → X → CoordinateContinuousEnd ι) (x) (k : Fin r), L k (x k) = 0 → bb r L x = 0
  | 0, _, _, k, _ => k.elim0
  | r + 1, L, x, k, h => by
    refine Fin.cases (fun h => ?_) (fun j h => ?_) k h
    · simp [bb, h]
    · have := norm_prod_bound_eq_zero r (Fin.tail L) (Fin.tail x) j h
      simp [bb, this]
theorem opT_eq_integral {t : X → H} {L : X → CoordinateContinuousEnd ι} {Φ : H → ι → ℂ} {a : H}
    (h : Integrable (fun x => L x (Φ (a * t x))) ν) : opT ν t L Φ a = ∫ x, L x (Φ (a * t x)) ∂ν := by
  funext p
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p).integral_comp_comm h
theorem iterated_operator_eq_integral_pi : ∀ (r : ℕ) (t : Fin r → X → H) (L : Fin r → X → CoordinateContinuousEnd ι), (∀ k, Measurable (t k)) → (∀ k, Continuous (L k)) →
    ∀ {Φ : H → ι → ℂ}, Measurable Φ → ∀ a, Integrable (fun x => bb r L x * ‖Φ (a * mm r t x)‖) (Measure.pi fun _ : Fin r => ν) →
    ch ν r t L Φ a = ∫ x, IteratedOperatorProduct r L x (Φ (a * mm r t x)) ∂(Measure.pi fun _ : Fin r => ν)
  | 0, t, L, ht, hL, Φ, hΦ, a, hi => by
    rw [Measure.pi_of_empty]
    simp [ch, IteratedOperatorProduct, mm]
  | r + 1, t, L, ht, hL, Φ, hΦ, a, hi => by
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => ν) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0 with he
    have ee : ∀ x, e x = (x 0, Fin.tail x) := fun x => rfl
    let π' := Measure.pi fun _ : Fin r => ν
    have tm : ∀ k, Measurable (Fin.tail t k) := fun k => ht _
    have tc : ∀ k, Continuous (Fin.tail L k) := fun k => hL _
    let g : X × (Fin r → X) → ι → ℂ := fun z => IteratedOperatorProduct r (Fin.tail L) z.2 (Φ (a * (t 0 z.1 * mm r (Fin.tail t) z.2)))
    let f2 : X × (Fin r → X) → ℝ := fun z => ‖L 0 z.1‖ * (bb r (Fin.tail L) z.2 * ‖Φ (a * (t 0 z.1 * mm r (Fin.tail t) z.2))‖)
    have hi2 : Integrable f2 (ν.prod π') := by
      refine (mp.integrable_comp_emb e.measurableEmbedding).1 ?_
      refine (congrArg (fun F => Integrable F _) ?_).mp hi
      funext x
      simp only [Function.comp, ee, f2, bb, mm, mul_assoc]
    have ms : Measurable fun z : X × (Fin r → X) => a * (t 0 z.1 * mm r (Fin.tail t) z.2) :=
      measurable_const.mul (((ht 0).comp measurable_fst).mul ((measurable_mm r _ tm).comp measurable_snd))
    have gm : StronglyMeasurable g :=
      stronglyMeasurable_clm_apply ((continuous_Kp r _ tc).stronglyMeasurable.comp_measurable measurable_snd)
        ((hΦ.comp ms).stronglyMeasurable)
    have hi3 : Integrable (fun z => ‖L 0 z.1‖ * ‖g z‖) (ν.prod π') := by
      refine hi2.mono' (by
        exact ((((hL 0).norm.stronglyMeasurable.comp_measurable measurable_fst).mul
          gm.norm)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact ((IteratedOperatorProduct r (Fin.tail L) z.2).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_kernelProduct_le r _ _) (norm_nonneg _))
    obtain ⟨s1, s2⟩ := step ν π' (hL 0).stronglyMeasurable gm hi3
    have hae : ∀ᵐ x ∂ν, L 0 x (ch ν r (Fin.tail t) (Fin.tail L) Φ (a * t 0 x)) = L 0 x (∫ y, g (x, y) ∂π') := by
      filter_upwards [hi2.prod_right_ae] with x hx
      by_cases h0 : L 0 x = 0
      · simp [h0]
      · have h4 := hx.const_mul (‖L 0 x‖⁻¹)
        have h5 : Integrable (fun y => bb r (Fin.tail L) y * ‖Φ (a * t 0 x * mm r (Fin.tail t) y)‖) π' := by
          refine (congrArg (fun F => Integrable F _) ?_).mp h4
          funext y
          simp only [f2, ← mul_assoc]
          rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]
        rw [iterated_operator_eq_integral_pi r _ _ tm tc hΦ _ h5]
        simp only [g, mul_assoc]
        rfl
    have e1 : ch ν (r + 1) t L Φ a = ∫ x, L 0 x (∫ y, g (x, y) ∂π') ∂ν := by
      show opT ν (t 0) (L 0) _ a = _
      rw [opT_eq_integral ν (s1.congr (hae.mono fun _ h => h.symm))]
      exact integral_congr_ae hae
    rw [e1, s2, ← mp.integral_comp' (fun z => L 0 z.1 (g z))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ee, g, IteratedOperatorProduct, mm]
    rfl
theorem ch2_eq {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (β : Measure Y) [SigmaFinite β] (r : ℕ) (t : Fin r → X → H) (L : Fin r → X → CoordinateContinuousEnd ι) (ht : ∀ k, Measurable (t k))
    (hL : ∀ k, Continuous (L k)) {tf : Y → H} (htf : Measurable tf) {Lf : Y → CoordinateContinuousEnd ι} (hLf : Continuous Lf)
    {G : H → ι → ℂ} (hG : Measurable G) (hΨ : Measurable (opT β tf Lf G)) (a : H)
    (hz : Integrable (fun z : (Fin r → X) × Y => (bb r L z.1 * ‖Lf z.2‖) * ‖G (a * (mm r t z.1 * tf z.2))‖)
      ((Measure.pi fun _ : Fin r => ν).prod β)) :
    ch ν r t L (opT β tf Lf G) a =
      ∫ z, (IteratedOperatorProduct r L z.1 * Lf z.2) (G (a * (mm r t z.1 * tf z.2))) ∂((Measure.pi fun _ : Fin r => ν).prod β) := by
  let π' := Measure.pi fun _ : Fin r => ν
  let g : (Fin r → X) × Y → ι → ℂ := fun z => Lf z.2 (G (a * (mm r t z.1 * tf z.2)))
  have ms : Measurable fun z : (Fin r → X) × Y => a * (mm r t z.1 * tf z.2) :=
    measurable_const.mul (((measurable_mm r t ht).comp measurable_fst).mul (htf.comp measurable_snd))
  have gm : StronglyMeasurable g :=
    stronglyMeasurable_clm_apply (hLf.stronglyMeasurable.comp_measurable measurable_snd) (hG.comp ms).stronglyMeasurable
  have bm : StronglyMeasurable (bb r L) := (continuous_norm_prod_bound r L hL).stronglyMeasurable
  have fib : ∀ᵐ x ∂π', bb r L x ≠ 0 → Integrable (fun y => ‖Lf y‖ * ‖G (a * mm r t x * tf y)‖) β ∧
      opT β tf Lf G (a * mm r t x) = ∫ y, g (x, y) ∂β := by
    filter_upwards [hz.prod_right_ae] with x hx h0
    have h1 : Integrable (fun y => ‖Lf y‖ * ‖G (a * mm r t x * tf y)‖) β := by
      refine (congrArg (fun F => Integrable F _) ?_).mp (hx.const_mul (bb r L x)⁻¹)
      funext y
      simp only [← mul_assoc]
      rw [inv_mul_cancel₀ h0, one_mul, mul_assoc]
    have h2 : StronglyMeasurable fun y => Lf y (G (a * mm r t x * tf y)) :=
      stronglyMeasurable_clm_apply hLf.stronglyMeasurable (hG.comp (measurable_const.mul htf)).stronglyMeasurable
    have h3 : Integrable (fun y => Lf y (G (a * mm r t x * tf y))) β :=
      h1.mono' h2.aestronglyMeasurable (ae_of_all _ fun y => (Lf y).le_opNorm _)
    refine ⟨h1, (opT_eq_integral β h3).trans ?_⟩
    simp only [g, mul_assoc]
  have hb : Integrable (fun x => ∫ y, (bb r L x * ‖Lf y‖) * ‖G (a * (mm r t x * tf y))‖ ∂β) π' := hz.integral_prod_left
  have hi : Integrable (fun x => bb r L x * ‖opT β tf Lf G (a * mm r t x)‖) π' := by
    refine hb.mono' ?_ ?_
    · exact (bm.mul ((hΨ.comp (measurable_const.mul (measurable_mm r t ht))).stronglyMeasurable.norm)).aestronglyMeasurable
    · filter_upwards [fib] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (bb_nonneg₂ r L x) (norm_nonneg _))]
      by_cases h0 : bb r L x = 0
      · simp [h0]
      · obtain ⟨f1, f2⟩ := hx h0
        have e : ∀ y, bb r L x * ‖Lf y‖ * ‖G (a * (mm r t x * tf y))‖ =
            bb r L x * (‖Lf y‖ * ‖G (a * mm r t x * tf y)‖) := fun y => by
          rw [mul_assoc (bb r L x), ← mul_assoc a]
        simp only [e]
        rw [integral_const_mul, f2]
        refine mul_le_mul_of_nonneg_left ?_ (bb_nonneg₂ r L x)
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) f1 (ae_of_all _ fun y => ?_))
        have := (Lf y).le_opNorm (G (a * (mm r t x * tf y)))
        rw [← mul_assoc a] at this
        simp only [g, ← mul_assoc a]
        exact this
  have hi3 : Integrable (fun z => ‖IteratedOperatorProduct r L z.1‖ * ‖g z‖) (π'.prod β) := by
    refine hz.mono' (((continuous_Kp r L hL).norm.stronglyMeasurable.comp_measurable measurable_fst).mul gm.norm).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul (norm_kernelProduct_le r L z.1) ((Lf z.2).le_opNorm _) (norm_nonneg _) (bb_nonneg₂ r L z.1)
  obtain ⟨-, s2⟩ := step π' β (continuous_Kp r L hL).stronglyMeasurable gm hi3
  rw [iterated_operator_eq_integral_pi ν r t L ht hL hΨ a hi]
  refine Eq.trans ?_ s2
  refine integral_congr_ae ?_
  filter_upwards [fib] with x hx
  by_cases h0 : bb r L x = 0
  · have : IteratedOperatorProduct r L x = 0 := norm_le_zero_iff.1 (h0 ▸ norm_kernelProduct_le r L x)
    simp [this]
  · rw [(hx h0).2]
end chain
end TwistedTraceFormula.TruncatedKernelOperator
end
end
section
open scoped Topology NNReal Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.TruncatedKernelOperator
section conv
variable {H ι : Type} [Fintype ι] [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
def IntegrableOnCompacts (G : H → ι → ℂ) : Prop := ∀ C : Set H, IsCompact C → IntegrableOn G C μ
variable {μ} {G : H → ι → ℂ} (hm : Measurable G) (hG : IntegrableOnCompacts μ G)
include hm hG
theorem int_sh {b : H → ℝ} (hb : Continuous b) (hc : HasCompactSupport b) (a : H) :
    Integrable (fun c => b c * ‖G (a * c)‖) μ := by
  obtain ⟨M, hM⟩ := hb.bounded_above_of_compact_support hc
  have hC : IsCompact ((fun x => a * x) '' tsupport b) := hc.isCompact.image (continuous_const.mul continuous_id)
  have h1 : IntegrableOn (fun c => b (a⁻¹ * c) * ‖G c‖) ((fun x => a * x) '' tsupport b) μ := by
    refine ((hG _ hC).norm.const_mul M).mono' ?_ (ae_of_all _ fun c => ?_)
    · exact ((hb.comp (continuous_const.mul continuous_id)).stronglyMeasurable.mul
        hm.stronglyMeasurable.norm).aestronglyMeasurable
    · rw [norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have h2 : Integrable (fun c => b (a⁻¹ * c) * ‖G c‖) μ := by
    refine h1.integrable_of_forall_notMem_eq_zero fun c hc' => ?_
    have : a⁻¹ * c ∉ tsupport b := fun h => hc' ⟨_, h, by simp⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  have := (measurePreserving_mul_left μ a).integrable_comp_of_integrable h2
  refine (congrArg (fun F => Integrable F _) ?_).mp this
  funext c
  simp
theorem cont_sh {κ : H → CoordinateContinuousEnd ι} (hk : Continuous κ) (hc : HasCompactSupport κ) :
    Continuous fun a => ∫ c, κ (a⁻¹ * c) (G c) ∂μ := by
  obtain ⟨M, hM⟩ := hk.bounded_above_of_compact_support hc
  rw [continuous_iff_continuousAt]
  intro a0
  obtain ⟨N, hN, hNa⟩ := exists_compact_mem_nhds a0
  have hC : IsCompact (N * tsupport κ) := hN.mul hc.isCompact
  refine continuousAt_of_dominated (bound := (N * tsupport κ).indicator fun c => M * ‖G c‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun a => ?_
    exact (stronglyMeasurable_clm_apply ((hk.comp (continuous_const.mul continuous_id)).stronglyMeasurable) hm.stronglyMeasurable).aestronglyMeasurable
  · filter_upwards [hNa] with a ha
    refine ae_of_all _ fun c => ?_
    by_cases h : c ∈ N * tsupport κ
    · rw [Set.indicator_of_mem h]
      exact ((κ (a⁻¹ * c)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    · have h1 : a⁻¹ * c ∉ tsupport κ := fun h' => h ⟨a, ha, _, h', by simp⟩
      have h0 : κ (a⁻¹ * c) = 0 := image_eq_zero_of_notMem_tsupport h1
      rw [Set.indicator_of_notMem h, h0]
      simp
  · exact (integrable_indicator_iff hC.measurableSet).2 ((hG _ hC).norm.const_mul M)
  · refine ae_of_all _ fun c => ?_
    exact (((hk.comp ((continuous_inv.mul continuous_const))).clm_apply continuous_const)).continuousAt
theorem cont_sh' {κ : H → CoordinateContinuousEnd ι} (hk : Continuous κ) (hc : HasCompactSupport κ) :
    Continuous fun a => ∫ c, κ c (G (a * c)) ∂μ := by
  have := cont_sh hm hG hk hc
  refine (congrArg Continuous ?_).mp this
  funext a
  rw [← integral_mul_left_eq_self _ a]
  simp
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {ζ : Measure Z} (φ : Z ≃ₜ H) {c : ℝ≥0}
  (hmap : Measure.map φ ζ = c • μ)
include hmap
theorem int_Z {b : Z → ℝ} (hb : Continuous b) (hc : HasCompactSupport b) (a : H) :
    Integrable (fun z => b z * ‖G (a * φ z)‖) ζ := by
  have h1 := int_sh hm hG (hb.comp φ.symm.continuous) (hc.comp_homeomorph φ.symm) a
  have h2 : Integrable (fun x => (b ∘ φ.symm) x * ‖G (a * x)‖) (Measure.map φ ζ) := by
    rw [hmap]
    exact h1.smul_measure ENNReal.coe_ne_top
  have := (φ.measurableEmbedding.integrable_map_iff).1 h2
  refine (congrArg (fun F => Integrable F _) ?_).mp this
  funext z
  simp
theorem cont_Z {κ : Z → CoordinateContinuousEnd ι} (hk : Continuous κ) (hc : HasCompactSupport κ) :
    Continuous fun a => ∫ z, κ z (G (a * φ z)) ∂ζ := by
  have h1 := cont_sh' hm hG (hk.comp φ.symm.continuous) (hc.comp_homeomorph φ.symm)
  have h2 : ∀ a, ∫ z, κ z (G (a * φ z)) ∂ζ = (c : ℝ) • ∫ x, κ (φ.symm x) (G (a * x)) ∂μ := by
    intro a
    have := φ.measurableEmbedding.integral_map (μ := ζ) (fun x => κ (φ.symm x) (G (a * x)))
    rw [hmap] at this
    rw [integral_smul_nnreal_measure] at this
    simp only [Homeomorph.symm_apply_apply] at this
    rw [← this]
    rfl
  simp only [h2]
  exact h1.const_smul (c : ℝ)
end conv
end TwistedTraceFormula.TruncatedKernelOperator
end
end
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.TruncatedKernelOperator
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
theorem tsum_le (Γ : Subgroup H) {C : Set H} (hC : IsCompact C) (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (w : H → ℝ≥0∞) (x : H) :
    ∑' g : Γ, (g • C).indicator w x ≤ ((C * C⁻¹ ∩ Γ : Set H).ncard : ℝ≥0∞) * w x := by
  have hF := disc _ (hC.mul hC.inv)
  by_cases hS : ∃ g₀ : Γ, x ∈ g₀ • C
  · obtain ⟨g₀, h₀⟩ := hS
    let S : Set Γ := {g | x ∈ g • C}
    have hmem : ∀ g : Γ, g ∈ S ↔ (g⁻¹ : H) * x ∈ C := fun g => by
      show x ∈ g • C ↔ _
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      rfl
    have hmaps : Set.MapsTo (fun g : Γ => ((g⁻¹ * g₀ : Γ) : H)) S (C * C⁻¹ ∩ Γ : Set H) := fun g hg => by
      refine ⟨⟨_, (hmem g).1 hg, _, Set.inv_mem_inv.2 ((hmem g₀).1 h₀), ?_⟩, (g⁻¹ * g₀).2⟩
      simp [mul_assoc]
    have hinj : Set.InjOn (fun g : Γ => ((g⁻¹ * g₀ : Γ) : H)) S := fun a _ b _ h => by
      have h' : a⁻¹ * g₀ = b⁻¹ * g₀ := Subtype.ext h
      simpa using h'
    have hSf : S.Finite := Set.Finite.of_injOn hmaps hinj hF
    have hcard : hSf.toFinset.card ≤ (C * C⁻¹ ∩ Γ : Set H).ncard := by
      rw [← Set.ncard_eq_toFinset_card S hSf]
      exact Set.ncard_le_ncard_of_injOn _ hmaps hinj hF
    rw [tsum_eq_sum (s := hSf.toFinset) fun g hg => Set.indicator_of_notMem (by simpa [S] using hg) _]
    calc ∑ g ∈ hSf.toFinset, (g • C).indicator w x ≤ ∑ g ∈ hSf.toFinset, w x :=
          Finset.sum_le_sum fun g _ => Set.indicator_le_self _ _ _
      _ = (hSf.toFinset.card : ℝ≥0∞) * w x := by simp
      _ ≤ _ := by gcongr
  · have : ∀ g : Γ, (g • C).indicator w x = 0 := fun g => Set.indicator_of_notMem (fun h => hS ⟨g, h⟩) _
    simp [this]
theorem fd_loc {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ)
    (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {w : H → ℝ≥0∞} (hw : Measurable w)
    (hinv : ∀ γ ∈ Γ, ∀ᵐ a ∂μ, w (γ * a) = w a) (hfin : ∫⁻ a in D, w a ∂μ ≠ ⊤) {C : Set H} (hC : IsCompact C) :
    ∫⁻ a in C, w a ∂μ ≠ ⊤ := by
  rw [hD.setLIntegral_eq_tsum' w C]
  have hms : ∀ g : Γ, MeasurableSet (g • C) := fun g => (hC.isClosed.smul g).measurableSet
  have e1 : ∀ g : Γ, ∫⁻ x in g • C ∩ D, w (g⁻¹ • x) ∂μ = ∫⁻ x in D, (g • C).indicator w x ∂μ := by
    intro g
    have h1 : ∫⁻ x in g • C ∩ D, w (g⁻¹ • x) ∂μ = ∫⁻ x in g • C ∩ D, w x ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae (hinv _ g⁻¹.2))
    rw [h1, lintegral_indicator (hms g), Measure.restrict_restrict (hms g)]
  simp only [e1]
  rw [← lintegral_tsum fun g => (hw.indicator (hms g)).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => tsum_le Γ hC disc w x)
  rw [lintegral_const_mul _ hw]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin
end TwistedTraceFormula.TruncatedKernelOperator
end
end
