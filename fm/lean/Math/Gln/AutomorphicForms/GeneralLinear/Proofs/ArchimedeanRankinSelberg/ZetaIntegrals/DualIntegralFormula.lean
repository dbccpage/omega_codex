import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.SignInvariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralFamilyHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

open GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel

theorem holomorphic_integral_of_dominated (hint : JacquetFunctionals.St_hint) {X : Type} [MeasurableSpace X] (m : Measure X) (S : Set X) (hS : MeasurableSet S) (hae : ∀ᵐ x ∂m, x ∈ S)
    (Φ : ℂ → X → ℂ) (U : Set ℂ) (hU : IsOpen U) (hm : ∀ s ∈ U, Measurable (Φ s)) (hd : ∀ x, DifferentiableOn ℂ (fun s => Φ s x) U)
    (G : X → ℝ) (hG : Integrable G m) (hb : ∀ s ∈ U, ∀ x ∈ S, ‖Φ s x‖ ≤ G x) :
    (∀ s ∈ U, Integrable (Φ s) m) ∧ DifferentiableOn ℂ (fun s => ∫ x, Φ s x ∂m) U ∧ ∀ s ∈ U, ‖∫ x, Φ s x ∂m‖ ≤ ∫ x, G x ∂m := by
  refine ⟨fun s hs => hG.mono' (hm s hs).aestronglyMeasurable (hae.mono fun x hx => hb s hs x hx), fun s₀ hs₀ => ?_,
    fun s hs => norm_integral_le_of_norm_le hG (hae.mono fun x hx => hb s hs x hx)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU s₀ hs₀
  have d := hint X m (fun x s => if x ∈ S then Φ s x else 0) (fun x => ‖G x‖) s₀ ε hε hG.norm
    (fun s hs => (Measurable.ite hS (hm s (hball hs)) measurable_const).aestronglyMeasurable)
    (fun x => by
      by_cases h : x ∈ S
      · simp only [if_pos h]; exact (hd x).mono hball
      · simp only [if_neg h]; exact differentiableOn_const _)
    (fun x s hs => by
      by_cases h : x ∈ S
      · simp only [if_pos h]; exact (hb s (hball hs) x h).trans (le_abs_self _)
      · simp only [if_neg h, norm_zero]; exact norm_nonneg _)
  have e : (fun s => ∫ x, Φ s x ∂m) = fun s => ∫ x, (if x ∈ S then Φ s x else 0) ∂m :=
    funext fun s => integral_congr_ae (hae.mono fun x hx => by simp only [if_pos hx])
  rw [e]; exact d.differentiableWithinAt

theorem two (hint : JacquetFunctionals.St_hint) {X : Type} [MeasurableSpace X] (m : Measure X) (S : Set X) (hS : MeasurableSet S) (hae : ∀ᵐ x ∂m, x ∈ S)
    (J : ℂ → ℂ → ℂ) (Ψ : ℂ → ℂ → X → ℂ) (V : Set ℂ) (hV : IsOpen V) (τ : ℝ) (hm : ∀ z ∈ V, ∀ s, Measurable (Ψ z s))
    (hdz : ∀ s x, DifferentiableOn ℂ (fun z => Ψ z s x) V) (hds : ∀ z x, Differentiable ℂ (fun s => Ψ z s x))
    (hmaj : ∀ a b : ℝ, τ < a → ∃ G : X → ℝ, Integrable G m ∧ ∀ z ∈ V, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ x ∈ S, ‖Ψ z s x‖ ≤ G x)
    (hJ : ∀ z s, Integrable (Ψ z s) m → J z s = ∫ x, Ψ z s x ∂m) :
    (∀ s : ℂ, τ < s.re → DifferentiableOn ℂ (fun z => J z s) V) ∧ (∀ z ∈ V, DifferentiableOn ℂ (J z) {s | τ < s.re}) ∧
      ∀ a b : ℝ, τ < a → ∃ C, ∀ z ∈ V, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖J z s‖ ≤ C := by
  refine ⟨fun s hs => ?_, fun z hz s₀ hs₀ => ?_, fun a b ha => ?_⟩
  · obtain ⟨G, hG, hb⟩ := hmaj s.re s.re hs
    have H := holomorphic_integral_of_dominated hint m S hS hae (fun z => Ψ z s) V hV (fun z hz => hm z hz s) (hdz s) G hG (fun z hz x hx => hb z hz s le_rfl le_rfl x hx)
    exact H.2.1.congr fun z hz => hJ z s (H.1 z hz)
  · have hs₀' : τ < s₀.re := hs₀
    obtain ⟨G, hG, hb⟩ := hmaj ((τ + s₀.re) / 2) (s₀.re + 1) (by linarith)
    have hU : IsOpen {s : ℂ | (τ + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have mem : s₀ ∈ {s : ℂ | (τ + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1} := ⟨by linarith, by linarith⟩
    have H := holomorphic_integral_of_dominated hint m S hS hae (fun s => Ψ z s) _ hU (fun s _ => hm z hz s) (fun x => (hds z x).differentiableOn) G hG
      (fun s hs x hx => hb z hz s hs.1.le hs.2.le x hx)
    have d : DifferentiableAt ℂ (fun s => ∫ x, Ψ z s x ∂m) s₀ := (H.2.1 s₀ mem).differentiableAt (hU.mem_nhds mem)
    refine (d.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds mem] with s hs using hJ z s (H.1 s hs)
  · obtain ⟨G, hG, hb⟩ := hmaj a b ha
    refine ⟨∫ x, G x ∂m, fun z hz s h1 h2 => ?_⟩
    have H := holomorphic_integral_of_dominated hint m S hS hae (fun z => Ψ z s) V hV (fun z hz => hm z hz s) (hdz s) G hG (fun z hz x hx => hb z hz s h1 h2 x hx)
    rw [hJ z s (H.1 z hz)]; exact H.2.2 z hz

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem exists_pbk_on_ball (hK : IsCompact {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) (F : ℂ → GL (Fin n) 𝕜 → ℂ) (hF : Hol F) (N : ℕ) (R : ℝ) : ∃ B, ∀ s ∈ Metric.ball (0 : ℂ) R, PBk N (F s) B := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) := (isCompact_closedBall 0 R).prod hK
  have : ∀ w : List (Fin n × Fin n × Bool), ∃ C, ∀ p ∈ Metric.closedBall (0 : ℂ) R ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}, ‖wordDerivative w (F p.1) p.2‖ ≤ C :=
    fun w => hK.exists_bound_of_continuousOn (hF w).2.continuousOn
  choose C hC using this
  have fin : {w : List (Fin n × Fin n × Bool) | w.length ≤ N}.Finite := List.finite_length_le _ _
  refine ⟨∑ w ∈ fin.toFinset, |C w|, fun s hs w hw x hx => ?_⟩
  refine le_trans (hC w (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩) (le_trans (le_abs_self _) ?_)
  exact Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) (fin.mem_toFinset.2 hw)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem differentiableOn_inI (Φ : ℂ → GL (Fin r) 𝕜 → ℂ) (U : Set ℂ) (h : ∀ x, DifferentiableOn ℂ (fun s => Φ s x) U) (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)) :
    DifferentiableOn ℂ (fun s => inI (Φ s) p.1 p.2) U := by
  simp only [iwasawaIntegrand_eq_ite]
  split_ifs
  · exact (h _).mul_const _
  · exact differentiableOn_const _

theorem zd_eq (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) [SFinite ν] (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ)
    (H : Integrable (fun q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) => inI (dualZetaUnipotentIntegrand W W' s q.2) q.1.1 q.1.2)
      ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1)))) :
    zd μ ν W W' s = ∫ q, inI (dualZetaUnipotentIntegrand W W' s q.2) q.1.1 q.1.2 ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) := by
  have := GeneralLinearForms.Proofs₂.RightTriangularIntegral.sfM μ r (n - r - 1)
  have e : ∀ o t, inI (archDualZetaIntegrand μ W W' s) o t = ∫ Y, inI (dualZetaUnipotentIntegrand W W' s Y) o t ∂muM μ r (n - r - 1) := fun o t => inI_zdI_eq_integral μ W W' s (o, t)
  unfold zd UnipotentQuotientIntegral₄
  simp only [e]
  rw [integral_prod _ H, integral_prod _ H.integral_prod_left]

end GeneralLinearForms.Proofs₂.ZetaIntegralFamilyHolomorphy
