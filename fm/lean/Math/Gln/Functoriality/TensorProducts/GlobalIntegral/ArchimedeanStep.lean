import Gln.Functoriality.TensorProducts.GlobalIntegral.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegralsInCone
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z
namespace GlobalIntegralLemmas
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open CyclicBaseChange.I.ComplexArchimedeanExponents (Pd ProductIntegralRepresentationLoss TCη productRepr_all ex_tau id_two id_open enorm_fprod)

theorem qT_snd_re {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} (i₀ : C.I) (T τ : ℝ) (j : ℕ) : (qT i₀ T τ j).2.re = τ * ((j : ℝ) + 1) := by
  simp [qT]

theorem norm_qT_snd_le {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} (i₀ : C.I) (T τ : ℝ) (hτ : 0 ≤ τ) (j : ℕ) :
    ‖(qT i₀ T τ j).2‖ ≤ |T| + τ * ((j : ℝ) + 1) := by
  simp only [qT]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
    have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem sum_norm_paddingParameter_le {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} (i₀ : C.I) {T τ Tm : ℝ} (hτ : 0 ≤ τ) (hT : |T| ≤ Tm) (d : ℕ) :
    ∑ j ∈ Finset.range d, ‖(qT i₀ T τ j).2‖ ≤ d * Tm + d * d * τ := by
  have := Finset.sum_le_card_nsmul (Finset.range d) (fun j => ‖(qT i₀ T τ j).2‖) (Tm + d * τ) fun j hj => by
    have hj' : (j : ℝ) + 1 ≤ d := by have := Finset.mem_range.1 hj; exact_mod_cast this
    refine (norm_qT_snd_le i₀ T τ hτ j).trans ?_
    nlinarith
  simp only [Finset.card_range, nsmul_eq_mul] at this
  linarith

theorem rho_le {γv γ x lam η d Tm α' τ S : ℝ} (h1 : γv ≤ γ) (h2 : 0 ≤ γv) (hx : 0 ≤ x) (hl : 1 ≤ lam) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hT : 0 ≤ Tm) (ha : 0 ≤ α') (hτ0 : 0 ≤ τ) (hτ : τ ≤ γ * (lam * η) + α' + 2) (hS : S ≤ d * Tm + d * d * τ) (hS0 : 0 ≤ S) :
    γv * (1 + x + lam * η + S) ≤ γ * (1 + x + d * Tm + d * d * (α' + 2)) * (lam + d * d * γ * lam) * (1 + η) := by
  have g0 : 0 ≤ γ := h2.trans h1
  set A0 := 1 + x + d * Tm + d * d * (α' + 2) with hA0
  set A1 := lam + d * d * γ * lam with hA1
  have a0 : 1 ≤ A0 := by
    have e1 : 0 ≤ d * Tm := mul_nonneg hd hT
    have e2 : 0 ≤ d * d * (α' + 2) := by positivity
    rw [hA0]; linarith
  have a1 : 1 ≤ A1 := by
    have e1 : 0 ≤ d * d * γ * lam := by positivity
    rw [hA1]; linarith
  have s1 : 1 + x + lam * η + S ≤ A0 + A1 * η := by
    have : d * d * τ ≤ d * d * (γ * (lam * η) + α' + 2) := mul_le_mul_of_nonneg_left hτ (by positivity)
    rw [hA0, hA1]; nlinarith
  have s2 : A0 + A1 * η ≤ A0 * A1 * (1 + η) := by nlinarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1)]
  have s3 : 0 ≤ 1 + x + lam * η + S := by positivity
  calc γv * (1 + x + lam * η + S) ≤ γ * (1 + x + lam * η + S) := mul_le_mul_of_nonneg_right h1 s3
    _ ≤ γ * (A0 * A1 * (1 + η)) := mul_le_mul_of_nonneg_left (s1.trans s2) g0
    _ = _ := by ring

theorem gi_meas {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} {Y : Type} [MeasurableSpace Y] {X₁ : Y → RP k → G ℝ n}
    {X₂ : Y → CP k → G ℂ n} (h₁ : ∀ v, Measurable fun y => X₁ y v) (h₂ : ∀ v, Measurable fun y => X₂ y v) :
    Measurable fun y => ((X₁ y, X₂ y) : RankinSelbergTheory.ArchimedeanGL₃ k n) := by
  have e := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.borel_eq (A := RP k → G ℝ n) (B := CP k → G ℂ n) (mA := MeasurableSpace.pi) (mB := MeasurableSpace.pi)
    (RankinSelbergTheory.giBorel (K := k) (n := n))
  rw [e]
  exact (CompatibilityTheory.measurable_pi_lambda _ h₁).prodMk (CompatibilityTheory.measurable_pi_lambda _ h₂)

theorem core2 (hI : IwasawaMeasureFormula) {k : CharactersWithLocalConditions.Fld} [NumberField k] {m d : ℕ} {f : ℂ → ℂ}
    {α α' : ℝ} {W : RP k → G ℝ (m + d + 1) → ℂ} {W' : CP k → G ℂ (m + d + 1) → ℂ} {w : RP k → G ℝ m → ℂ} {w' : CP k → G ℂ m → ℂ}
    (hle : m ≤ m + d + 1) {I : RankinSelbergTheory.ArchimedeanGL₃ k (m + d + 1) → ℂ → ℂ} {c : ℂ} (Im : ∀ s, Measurable (I · s))
    (Id : ∀ x, Differentiable ℂ (I x) ∧ ∀ s : ℂ, α + α' < s.re →
      I x s = c * f s * ((∏ v, PsiM hle s (rt (x.1 v) (W v)) (w v)) * ∏ v, PsiM hle s (rt (x.2 v) (W' v)) (w' v)))
    (c0 : c ≠ 0) (df : Differentiable ℂ f) {lam : ℝ} (hl : 1 ≤ lam) {z₀ : ℂ} (hz : z₀.re = 0) {c₁ : ℂ}
    (hc₁ : c₁ = ((α + α' : ℝ) : ℂ) + (lam : ℂ) + z₀) {c₀ η R₀ : ℝ} {r : ℕ} (hTη : TCη c₀ R₀ r η) {C : ℝ}
    (hC : ∀ x (s : ℂ), ‖s‖ ≤ lam * R₀ + ‖c₁‖ → ‖I x s‖ ≤ C * ((∏ v, hM (x.1 v)) * ∏ v, hM (x.2 v)) ^ r)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ c₀ * (1 + η))
    (hW : ∀ v, WhittakerWithSharpGauge true α (W v) ∧ WhittakerWithSharpGauge false α' (w v)) (hW' : ∀ v, WhittakerWithSharpGauge true α (W' v) ∧ WhittakerWithSharpGauge false α' (w' v))
    {PR : RP k → ℂ → ℂ} {PC : CP k → ℂ → ℂ}
    (dPR : ∀ v, DifferentiableOn ℂ (PR v) {s | α + α' < s.re}) (dPC : ∀ v, DifferentiableOn ℂ (PC v) {s | α + α' < s.re})
    (pdR : ∀ v, Pd (α + α') (lam * η) ρ (PR v) (TranslatedZetaIntegral₂ hle (W v) (w v)) (TranslatedZetaMajorant₂ hle (α + α' + lam / 2) (W v) (w v)) hM)
    (pdC : ∀ v, Pd (α + α') (lam * η) ρ (PC v) (TranslatedZetaIntegral₂ hle (W' v) (w' v)) (TranslatedZetaMajorant₂ hle (α + α' + lam / 2) (W' v) (w' v)) hM)
    {t : RP k → ℕ} {t' : CP k → ℕ} {s₀ : ℂ} (polR : ∀ v, Pol s₀ (t v) (PR v)) (polC : ∀ v, Pol s₀ (t' v) (PC v))
    (l2 : 2 * lam ≤ lam * η) (hs₀ : s₀ ∈ Metric.ball c₁ (2 * lam)) :
    ((∑ v, (t v : ℕ∞)) + ∑ v, (t' v : ℕ∞)) ≤ analyticOrderAt f s₀ := by
  have l0 : 0 < lam := by linarith
  let Pf : RP k ⊕ CP k → ℂ → ℂ := Sum.elim PR PC
  let Qf : RP k ⊕ CP k → ℂ → G ℝ (m + d + 1) × G ℂ (m + d + 1) → ℂ :=
    Sum.elim (fun v s z => TranslatedZetaIntegral₂ hle (W v) (w v) s z.1) (fun v s z => TranslatedZetaIntegral₂ hle (W' v) (w' v) s z.2)
  let Rf : RP k ⊕ CP k → ℝ → G ℝ (m + d + 1) × G ℂ (m + d + 1) → ℝ≥0∞ :=
    Sum.elim (fun v σ z => TranslatedZetaMajorant₂ hle (α + α' + lam / 2) (W v) (w v) σ z.1) (fun v σ z => TranslatedZetaMajorant₂ hle (α + α' + lam / 2) (W' v) (w' v) σ z.2)
  let hf' : RP k ⊕ CP k → G ℝ (m + d + 1) × G ℂ (m + d + 1) → ℝ := Sum.elim (fun v z => hM z.1) (fun v z => hM z.2)
  have B : ∀ i, Pd (α + α') (lam * η) ρ (Pf i) (Qf i) (Rf i) (hf' i) := fun i =>
    Sum.rec (fun v => pd_comp_of_leftInverse (fun z => (z, (1 : G ℂ (m + d + 1)))) Prod.fst (measurable_id.prodMk measurable_const)
        (fun z => rfl) (pdR v))
      (fun v => pd_comp_of_leftInverse (fun z => ((1 : G ℝ (m + d + 1)), z)) Prod.snd (measurable_const.prodMk measurable_id)
        (fun z => rfl) (pdC v)) i
  have hRm : ∀ i σ, Measurable (Rf i σ) := fun i σ =>
    Sum.rec (fun v => (measurable_translatedZetaMajorant₂ hI hle _ σ (hW v).1.cont (hW v).2.cont).comp measurable_fst)
      (fun v => (measurable_translatedZetaMajorant₂ hI hle _ σ (hW' v).1.cont (hW' v).2.cont).comp measurable_snd) i
  have h1 : ∀ j z, 1 ≤ hf' j z := fun j z => Sum.rec (fun v => one_le_matrixHeight₂ _) (fun v => one_le_matrixHeight₂ _) j
  obtain ⟨Y, mY, ν, X, κ, D, Hh, sf, mX, mκ, mD, mH, pp, pe, pb⟩ :=
    productRepr_all (((1 : G ℝ (m + d + 1)), (1 : G ℂ (m + d + 1)))) Finset.univ h1 hRm B
  let xI : Y → RankinSelbergTheory.ArchimedeanGL₃ k (m + d + 1) := fun y => ((fun v => (X y (Sum.inl v)).1), fun v => (X y (Sum.inr v)).2)
  have residualSystemMaximalIdeal : Measurable xI := gi_meas (fun v => measurable_fst.comp (mX (Sum.inl v))) (fun v => measurable_snd.comp (mX (Sum.inr v)))
  have hsplitQ : ∀ y (s : ℂ), ∏ i, Qf i s (X y i) =
      (∏ v, PsiM hle s (rt ((xI y).1 v) (W v)) (w v)) * ∏ v, PsiM hle s (rt ((xI y).2 v) (W' v)) (w' v) := fun y s => by
    rw [Fintype.prod_sum_type]; rfl
  have hsplitH : ∀ y, ∏ i, hf' i (X y i) = (∏ v, hM ((xI y).1 v)) * ∏ v, hM ((xI y).2 v) := fun y => by
    rw [Fintype.prod_sum_type]; rfl
  have cf : Continuous fun s => c * f s := continuous_const.mul df.continuous
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall c₁ (lam / 2)).exists_bound_of_continuousOn cf.continuousOn
  have hIb : ∀ y s, ‖s - ((((α + α' : ℝ) : ℂ) + lam : ℂ) + z₀)‖ ≤ lam * R₀ → ‖I (xI y) s‖ ≤ |C| * Hh y ^ r := fun y s hs => by
    rw [← hc₁] at hs
    have n1 : ‖s‖ ≤ lam * R₀ + ‖c₁‖ := by
      have := norm_add_le (s - c₁) c₁
      rw [sub_add_cancel] at this
      linarith
    refine (hC (xI y) s n1).trans ?_
    have hp1 : 1 ≤ (∏ v, hM ((xI y).1 v)) * ∏ v, hM ((xI y).2 v) := by
      rw [← hsplitH]
      calc (1 : ℝ) = ∏ _i : RP k ⊕ CP k, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ i, hf' i (X y i) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => h1 i _
    have hp2 : (∏ v, hM ((xI y).1 v)) * ∏ v, hM ((xI y).2 v) ≤ Hh y := by rw [← hsplitH]; exact (pp y).2.2
    have q0 : 0 ≤ ((∏ v, hM ((xI y).1 v)) * ∏ v, hM ((xI y).2 v)) ^ r := pow_nonneg (zero_le_one.trans hp1) r
    calc C * ((∏ v, hM ((xI y).1 v)) * ∏ v, hM ((xI y).2 v)) ^ r
        ≤ |C| * ((∏ v, hM ((xI y).1 v)) * ∏ v, hM ((xI y).2 v)) ^ r := mul_le_mul_of_nonneg_right (le_abs_self C) q0
      _ ≤ |C| * Hh y ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hp1) hp2 r) (abs_nonneg C)
  have hMb : ∀ y (s : ℂ), α + α' + lam / 2 ≤ s.re → s.re ≤ α + α' + 3 * lam / 2 →
      ‖∏ i, Qf i s (X y i)‖ₑ ≤ ∏ i, Rf i (α + α' + 3 * lam / 2) (X y i) := fun y s l1 l2 => by
    rw [enorm_fprod]
    refine Finset.prod_le_prod' fun i _ => ?_
    rcases i with v | v
    · show ‖PsiM hle s (rt (X y (Sum.inl v)).1 (W v)) (w v)‖ₑ ≤ SM' hle (α + α' + 3 * lam / 2) (rt (X y (Sum.inl v)).1 (W v)) (w v) +
        SM' hle (α + α' + lam / 2) (rt (X y (Sum.inl v)).1 (W v)) (w v)
      exact (enorm_rankinSelberg_le_majorant_add hle l1 l2 ((hW v).1.cont.comp (continuous_id.mul continuous_const)) (hW v).2.cont).trans (le_of_eq (add_comm _ _))
    · show ‖PsiM hle s (rt (X y (Sum.inr v)).2 (W' v)) (w' v)‖ₑ ≤ SM' hle (α + α' + 3 * lam / 2) (rt (X y (Sum.inr v)).2 (W' v)) (w' v) +
        SM' hle (α + α' + lam / 2) (rt (X y (Sum.inr v)).2 (W' v)) (w' v)
      exact (enorm_rankinSelberg_le_majorant_add hle l1 l2 ((hW' v).1.cont.comp (continuous_id.mul continuous_const)) (hW' v).2.cont).trans (le_of_eq (add_comm _ _))
  obtain ⟨J, dJ, eJ⟩ := continuation_after_affine_substitution hTη hl z₀ hz (C := |C|) (C₁ := C₁) ρ0 hρ mκ mD mH
    (Ip := fun y s => I (xI y) s) (Fc := fun s => c * f s) (Mq := fun s y => ∏ i, Qf i s (X y i))
    (Bb := fun σ y => ∏ i, Rf i σ (X y i))
    (fun σ => Finset.measurable_prod _ fun i _ => (hRm i σ).comp (mX i)) (fun s => (Im s).comp residualSystemMaximalIdeal)
    (fun y => ⟨(pp y).1, (pp y).2.1⟩) (fun y => (Id (xI y)).1) hIb
    (fun y s hs => by rw [hsplitQ, (Id (xI y)).2 s hs])
    (fun s hs => hC₁ s (Metric.mem_closedBall.2 (by rw [dist_eq_norm, hc₁]; exact hs))) hMb
    (fun σ σ' h1 h2 h3 => pb σ σ' h1 h2 h3)
  rw [← hc₁] at dJ
  have eqJ : ∀ s : ℂ, α + α' < s.re → s.re ≤ α + α' + lam * η → J s = c * f s * ∏ i, Pf i s := fun s l1 l2 => by
    rw [eJ s l1, pe s l1 l2]
  let tt : RP k ⊕ CP k → ℕ := Sum.elim t t'
  have pol : ∀ i, Pol s₀ (tt i) (Pf i) := fun i => Sum.rec (fun v => polR v) (fun v => polC v) i
  choose xv av Ev pv qv da dE eqv oa oE ineq using pol
  have dP : ∀ i, DifferentiableOn ℂ (Pf i) {s | α + α' < s.re} := fun i => Sum.rec (fun v => dPR v) (fun v => dPC v) i
  have eq2 : ∀ i (s : ℂ), α + α' < s.re → Pf i s * av i s = Ev i s := fun i =>
    id_two ((dP i).mul (da i).differentiableOn) (dE i) fun s hs => (eqv i s hs).symm
  have dA : Differentiable ℂ (fun s => ∏ i, av i s) := Differentiable.fun_finsetProd fun i _ => da i
  have dEE : Differentiable ℂ (fun s => ∏ i, Ev i s) := Differentiable.fun_finsetProd fun i _ => dE i
  have cre : c₁.re = α + α' + lam := by rw [hc₁]; simp [hz]
  have mc : c₁ ∈ Metric.ball c₁ (2 * lam) := Metric.mem_ball_self (by linarith)
  have ev : (fun s => J s * ∏ i, av i s) =ᶠ[𝓝 c₁] fun s => c * f s * ∏ i, Ev i s := by
    have o : ∀ᶠ s : ℂ in 𝓝 c₁, s.re ∈ Ioo (α + α') (α + α' + lam * η) :=
      (Complex.continuous_re.tendsto c₁).eventually (Ioo_mem_nhds (by rw [cre]; linarith) (by rw [cre]; linarith))
    filter_upwards [o] with s hs
    rw [eqJ s hs.1 hs.2.le, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => eq2 i s hs.1]
  have eqB := id_open Metric.isOpen_ball (convex_ball c₁ (2 * lam)).isPreconnected (dJ.mul dA.differentiableOn)
    (((differentiable_const c).mul df).mul dEE).differentiableOn mc ev
  have ev₀ : (fun s => J s * ∏ i, av i s) =ᶠ[𝓝 s₀] fun s => c * f s * ∏ i, Ev i s := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs₀] with s hs using eqB hs
  have aJ : AnalyticAt ℂ J s₀ := dJ.analyticAt (Metric.isOpen_ball.mem_nhds hs₀)
  have oA := ord_fprod Finset.univ (f := av) (z := s₀) fun i => (da i).analyticAt _
  have oE' := ord_fprod Finset.univ (f := Ev) (z := s₀) fun i => (dE i).analyticAt _
  have o1 : analyticOrderAt (fun s => J s * ∏ i, av i s) s₀ = analyticOrderAt J s₀ + ∑ i, (pv i : ℕ∞) := by
    rw [show (fun s => J s * ∏ i, av i s) = J * fun s => ∏ i, av i s from rfl, analyticOrderAt_mul aJ oA.1, oA.2]
    simp only [oa]
  have o2 : analyticOrderAt (fun s => c * f s * ∏ i, Ev i s) s₀ = analyticOrderAt f s₀ + ∑ i, (qv i : ℕ∞) := by
    have ac : AnalyticAt ℂ (fun _ : ℂ => c) s₀ := analyticAt_const
    rw [show (fun s => c * f s * ∏ i, Ev i s) = ((fun _ => c) * f) * fun s => ∏ i, Ev i s from rfl,
      analyticOrderAt_mul (ac.mul (df.analyticAt _)) oE'.1, analyticOrderAt_mul ac (df.analyticAt _),
      ac.analyticOrderAt_eq_zero.2 c0, zero_add, oE'.2]
    simp only [oE]
  have key : analyticOrderAt J s₀ + ∑ i, (pv i : ℕ∞) = analyticOrderAt f s₀ + ∑ i, (qv i : ℕ∞) := by
    rw [← o1, ← o2]; exact analyticOrderAt_congr ev₀
  have ineqN : ∀ i, tt i + qv i ≤ pv i := fun i => by have := ineq i; omega
  have sN : ∑ i, (tt i : ℕ∞) + ∑ i, (qv i : ℕ∞) ≤ ∑ i, (pv i : ℕ∞) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by exact_mod_cast ineqN i
  have fin : ∑ i, (qv i : ℕ∞) ≠ ⊤ := by
    rw [← Nat.cast_sum]; exact ENat.coe_ne_top _
  have st : ∑ i, (tt i : ℕ∞) ≤ analyticOrderAt f s₀ := by
    have : ∑ i, (tt i : ℕ∞) + ∑ i, (qv i : ℕ∞) ≤ analyticOrderAt f s₀ + ∑ i, (qv i : ℕ∞) :=
      sN.trans (le_add_self.trans key.le)
    exact (ENat.add_le_add_iff_right fin).1 this
  have sp : ∑ i, (tt i : ℕ∞) = (∑ v, (t v : ℕ∞)) + ∑ v, (t' v : ℕ∞) := by
    rw [Fintype.sum_sum_type]; rfl
  rw [← sp]; exact st

theorem core (hI : IwasawaMeasureFormula) (hG : PaddingTheorem) (hR : GlobalIntegralTranslates)
    {k : CharactersWithLocalConditions.Fld} [NumberField k] {m d : ℕ} {a : Cusp k (Fin (m + d + 1))} {π : Cusp k (Fin m)} {f : ℂ → ℂ}
    (hm : 0 < m) (ua : a.Unitary) (uπ : π.Unitary) (hf : CyclicBaseChange.IsFinitePartLFunction a π f)
    (CR : CF ℝ) (CC : CF ℂ) (iR : CR.I) (iC : CC.I) {α α' : ℝ} (a0 : 0 ≤ α) (a0' : 0 ≤ α')
    (W : RP k → G ℝ (m + d + 1) → ℂ) (W' : CP k → G ℂ (m + d + 1) → ℂ) (w : RP k → G ℝ m → ℂ) (w' : CP k → G ℂ m → ℂ)
    (hW : ∀ v, WhittakerWithSharpGauge true α (W v) ∧ WhittakerWithSharpGauge false α' (w v)) (hW' : ∀ v, WhittakerWithSharpGauge true α (W' v) ∧ WhittakerWithSharpGauge false α' (w' v))
    (F1 : RankinSelbergTheory.Fac true a (archimedeanPureTensor W W')) (F2 : RankinSelbergTheory.Fac false π (archimedeanPureTensor w w'))
    (Φ : RP k → Tw ℝ) (Φ' : CP k → Tw ℂ) (T : RP k → ℝ) (T' : CP k → ℝ) (t : RP k → ℕ) (t' : CP k → ℕ) (s₀ : ℂ)
    (hh : RP k → ℂ → ℂ) (hh' : CP k → ℂ → ℂ) (dh : ∀ v, Differentiable ℂ (hh v)) (dh' : ∀ v, Differentiable ℂ (hh' v))
    (h0 : ∀ v, hh v 0 ≠ 0) (h0' : ∀ v, hh' v 0 ≠ 0)
    (hP : ∀ v (τ : ℝ), hh v τ ≠ 0 → Pol s₀ (t v) (AdjacentRankRankinSelbergIntegral · (W v) (characterPadding CR (qT iR (T v) τ) (w v) (fun j => Φ v j) d)))
    (hP' : ∀ v (τ : ℝ), hh' v τ ≠ 0 → Pol s₀ (t' v) (AdjacentRankRankinSelbergIntegral · (W' v) (characterPadding CC (qT iC (T' v) τ) (w' v) (fun j => Φ' v j) d))) :
    ((∑ v, (t v : ℕ∞)) + ∑ v, (t' v : ℕ∞)) ≤ analyticOrderAt f s₀ := by
  have hle : m ≤ m + d + 1 := by omega
  obtain ⟨I, c, c0, Im, Ib, Id⟩ := hR k (m + d + 1) m (by omega) a π f α α' W W' w w' hm ua uπ hf a0 a0' hW hW' F1 F2
  obtain ⟨γR, γR0, hγR⟩ := hG ℝ CR m d
  obtain ⟨γC, γC0, hγC⟩ := hG ℂ CC m d
  obtain ⟨γ, gR, gC, g0⟩ : ∃ γ : ℝ, γR ≤ γ ∧ γC ≤ γ ∧ 0 ≤ γ :=
    ⟨max γR γC, le_max_left _ _, le_max_right _ _, γR0.le.trans (le_max_left _ _)⟩
  have x0 : 0 ≤ α + α' := by linarith
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = α + α' + |s₀.re| + 1 := ⟨_, rfl⟩
  have hl : 1 ≤ lam := by have := abs_nonneg s₀.re; linarith
  have l0 : 0 < lam := by linarith
  obtain ⟨z₀, hz₀⟩ : ∃ z : ℂ, z = (s₀.im : ℂ) * Complex.I := ⟨_, rfl⟩
  have hz : z₀.re = 0 := by simp [hz₀]
  obtain ⟨Tm, hTm⟩ : ∃ T₁ : ℝ, T₁ = (∑ v, |T v|) + ∑ v, |T' v| := ⟨_, rfl⟩
  have s1 : 0 ≤ ∑ v, |T v| := Finset.sum_nonneg fun v _ => abs_nonneg _
  have s2 : 0 ≤ ∑ v, |T' v| := Finset.sum_nonneg fun v _ => abs_nonneg _
  have Tm0 : 0 ≤ Tm := by linarith
  have hTv : ∀ v, |T v| ≤ Tm := fun v => by
    have := Finset.single_le_sum (f := fun v => |T v|) (fun v _ => abs_nonneg _) (Finset.mem_univ v); linarith
  have hTv' : ∀ v, |T' v| ≤ Tm := fun v => by
    have := Finset.single_le_sum (f := fun v => |T' v|) (fun v _ => abs_nonneg _) (Finset.mem_univ v); linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c' : ℝ, c' = γ * (1 + (α + α') + d * Tm + d * d * (α' + 2)) * (lam + d * d * γ * lam) := ⟨_, rfl⟩
  have c00 : 0 ≤ c₀ := by rw [hc₀]; positivity
  obtain ⟨R₀, hR₀⟩ := CyclicBaseChange.I.tCG c₀
  obtain ⟨c₁, hc₁⟩ : ∃ z : ℂ, z = ((α + α' : ℝ) : ℂ) + (lam : ℂ) + z₀ := ⟨_, rfl⟩
  obtain ⟨C, r, hC⟩ := Ib (lam * R₀ + ‖c₁‖)
  obtain ⟨η₀, hη₀⟩ := hR₀ r
  obtain ⟨η, hη⟩ : ∃ e : ℝ, e = max η₀ 2 := ⟨_, rfl⟩
  have η2 : 2 ≤ η := hη ▸ le_max_right _ _
  have hTη : TCη c₀ R₀ r η := hη₀ η (hη ▸ le_max_left _ _)
  have lη : 0 < lam * η := mul_pos l0 (by linarith)
  have l2 : 2 * lam ≤ lam * η := by rw [mul_comm 2 lam]; exact mul_le_mul_of_nonneg_left η2 l0.le
  obtain ⟨T₀, hT₀⟩ : ∃ T₁ : ℝ, T₁ = γ * (lam * η) + α' + 1 := ⟨_, rfl⟩
  have gl : 0 ≤ γ * (lam * η) := mul_nonneg g0 lη.le
  have T00 : 0 ≤ T₀ := by rw [hT₀]; linarith
  obtain ⟨τ, τ1, τ2, τ3⟩ := ex_tau (ι := RP k ⊕ CP k) (G := Sum.elim hh hh') (R := T₀ + 2) T00 (by linarith)
    (fun i => Sum.rec (fun v => (dh v).differentiableOn) (fun v => (dh' v).differentiableOn) i)
    (fun i => Sum.rec (fun v => h0 v) (fun v => h0' v) i)
  have τ0 : 0 ≤ τ := T00.trans τ1
  have τle : τ ≤ γ * (lam * η) + α' + 2 := by rw [hT₀] at τ2; linarith
  have τge : γ * (lam * η) + α' + 1 ≤ τ := by rw [hT₀] at τ1; exact τ1
  have cq1 : ∀ γv : ℝ, γv ≤ γ → α' + γv * (lam * η) < τ * (((0 : ℕ) : ℝ) + 1) := fun γv h => by
    have : γv * (lam * η) ≤ γ * (lam * η) := mul_le_mul_of_nonneg_right h lη.le
    simp only [Nat.cast_zero, zero_add, mul_one]; linarith
  have cq2 : ∀ γv : ℝ, γv ≤ γ → ∀ j : ℕ, τ * ((j : ℝ) + 1) + γv * (lam * η) < τ * (((j + 1 : ℕ) : ℝ) + 1) := fun γv h j => by
    have : γv * (lam * η) ≤ γ * (lam * η) := mul_le_mul_of_nonneg_right h lη.le
    have e : τ * (((j + 1 : ℕ) : ℝ) + 1) = τ * ((j : ℝ) + 1) + τ := by push_cast; ring
    rw [e]; linarith
  have pgR := fun v => hγR α α' (lam * η) (qT iR (T v) τ) (W v) (w v) (Φ v) a0 a0' lη
    (by rw [qT_snd_re]; exact cq1 γR gR) (fun j => by rw [qT_snd_re, qT_snd_re]; exact cq2 γR gR j) (hW v).1 (hW v).2
  have pgC := fun v => hγC α α' (lam * η) (qT iC (T' v) τ) (W' v) (w' v) (Φ' v) a0 a0' lη
    (by rw [qT_snd_re]; exact cq1 γC gC) (fun j => by rw [qT_snd_re, qT_snd_re]; exact cq2 γC gC j) (hW' v).1 (hW' v).2
  obtain ⟨ρ, hρ⟩ : ∃ ρ' : ℝ, ρ' = c₀ * (1 + η) := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg c00 (by linarith)
  have ydef1 : α + α' < α + α' + lam / 2 := by linarith
  have ydef2 : α + α' + lam / 2 ≤ α + α' + lam * η := by linarith
  have rb : ∀ γv S : ℝ, γv ≤ γ → 0 ≤ γv → S ≤ d * Tm + d * d * τ → 0 ≤ S → γv * (1 + α + α' + lam * η + S) ≤ ρ :=
    fun γv S h1 h2 h3 h4 => by
      rw [hρ, hc₀, show 1 + α + α' + lam * η + S = 1 + (α + α') + lam * η + S by ring]
      exact rho_le h1 h2 x0 hl (by linarith) (Nat.cast_nonneg d) Tm0 a0' τ0 τle h3 h4
  have pdR : ∀ v, Pd (α + α') (lam * η) ρ (fun s => AdjacentRankRankinSelbergIntegral s (W v) (characterPadding CR (qT iR (T v) τ) (w v) (fun j => Φ v j) d))
      (TranslatedZetaIntegral₂ hle (W v) (w v)) (TranslatedZetaMajorant₂ hle (α + α' + lam / 2) (W v) (w v)) hM := fun v => by
    obtain ⟨Y, mY, ν, X, κ, D, H, ρ', sf, mX, mκ, mD, mH, r0, r1, p, e, b⟩ := (pgR v).2
    exact paddedIntegralBounds_translatedZeta hI (hW v).1.cont (hW v).2.cont ydef1 ydef2 ⟨Y, mY, ν, X, κ, D, H, ρ', sf, mX, mκ, mD, mH, r0,
      r1.trans (rb γR _ gR γR0.le (sum_norm_paddingParameter_le iR τ0 (hTv v) d) (Finset.sum_nonneg fun j _ => norm_nonneg _)), p, e, b⟩
  have pdC : ∀ v, Pd (α + α') (lam * η) ρ (fun s => AdjacentRankRankinSelbergIntegral s (W' v) (characterPadding CC (qT iC (T' v) τ) (w' v) (fun j => Φ' v j) d))
      (TranslatedZetaIntegral₂ hle (W' v) (w' v)) (TranslatedZetaMajorant₂ hle (α + α' + lam / 2) (W' v) (w' v)) hM := fun v => by
    obtain ⟨Y, mY, ν, X, κ, D, H, ρ', sf, mX, mκ, mD, mH, r0, r1, p, e, b⟩ := (pgC v).2
    exact paddedIntegralBounds_translatedZeta hI (hW' v).1.cont (hW' v).2.cont ydef1 ydef2 ⟨Y, mY, ν, X, κ, D, H, ρ', sf, mX, mκ, mD, mH, r0,
      r1.trans (rb γC _ gC γC0.le (sum_norm_paddingParameter_le iC τ0 (hTv' v) d) (Finset.sum_nonneg fun j _ => norm_nonneg _)), p, e, b⟩
  have hs₀ : s₀ ∈ Metric.ball c₁ (2 * lam) := by
    have e : s₀ - c₁ = ((s₀.re - (α + α') - lam : ℝ) : ℂ) := by
      rw [hc₁, hz₀]; apply Complex.ext <;> simp <;> ring
    rw [Metric.mem_ball, dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have := neg_abs_le s₀.re
    have := le_abs_self s₀.re
    constructor <;> linarith
  have df : Differentiable ℂ f := let ⟨P, Pd', ε, _, df, _⟩ := hf; df
  exact core2 hI hle Im Id c0 df hl hz hc₁ hTη hC ρ0 hρ.le hW hW' (fun v => (pgR v).1) (fun v => (pgC v).1) pdR pdC
    (fun v => hP v τ (τ3 (Sum.inl v))) (fun v => hP' v τ (τ3 (Sum.inr v))) l2 hs₀
end GlobalIntegralLemmas
end FontaineMazurTheory.Z
