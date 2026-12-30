import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEulerFactorisation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.St_trans → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_mod →
    ReductionTheory.St_int0 → ReductionTheory.St_vol → ReductionTheory.St_eu1 → ReductionTheory.St_eu → MellinIntegralSlabBound → UnipotentCompactSetClopen → TorusTranslationIntegrability → GaugeBoundedProductIntegral → RamifiedIntegralOfTestFamily → EulerProductFromLocalFactors → St_end := by
  intro _ _ _ _ hln _ _ hom _ _ _ _ _ _ _ hT hI hZ hE k _ _ _ m κ R hm hκ hR
  obtain ⟨ε, hε0, hε2, hZε⟩ := hZ k m κ R hm hκ hR
  refine ⟨ε, hε0, hε2, fun t ε' Kb M₀ K W₀ s₀ β hε' hW₀ hβ hs₀ => ?_⟩
  obtain ⟨c, Cz, hc, hCz, hZc⟩ := hZε t ε' Kb M₀ K W₀ β hε' hW₀ hβ
  obtain ⟨CI, hCI⟩ := hI k m κ R M₀ K Kb hm hκ
  have hlm : Measurable (lnd : G k m → ℝ) := (hom k m).lnd.1.measurable
  set δ : ℝ := Real.exp (∑ i, ((m : ℝ) - 1 - 2 * i.val) * ln (t i)) with hδ
  set D : ℝ := δ * Real.exp ((R + κ) * |lnd (dg t : G k m)|) with hD
  set Q : ℝ := (R + ‖s₀‖) * (1 + R) + (R + ‖s₀‖) * |CI| + 1 with hQ
  have hR0 : 0 < R := by linarith
  have hD0 : 0 ≤ D := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨max (D * Q / c) Cz, fun S ε₁ M M' a b b₀ E P K' hε₁ hM' hF hb hβ' hbn hbi hmeas hZ0 hZa hLoc hCont => ?_⟩
  obtain ⟨hIint, hIdiff, hIbd⟩ := hCI (a 0) b hF.ga hb hmeas hZa
  obtain ⟨hZd, hZlow⟩ := hZc S ε₁ M M' a b b₀ hε₁ hM' hF hb hβ' hbn hbi hmeas hZ0 hZa
  obtain ⟨J, hJd, hJb, hP, hJeq⟩ := hCont
  set Z : ℂ → ℂ := fun s => ∫ g in {g | ∀ v ∉ S, NK v g}, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0 with hZdef
  set Ip : ℂ → ℂ := fun s => ∫ g in {g | 0 ≤ lnd g}, a 0 g * b g * exp ((s - κ) * lnd g) ∂qm k m 0 with hIpdef
  set ef : ℂ → ℂ := fun s => (δ : ℂ) * exp (-((s - κ) * lnd (dg t : G k m))) with hefdef
  have hK' : 0 ≤ K' := (norm_nonneg _).trans hP
  have hL : ln M' ≤ 0 := by
    obtain ⟨h1, h2, h3⟩ := hM'
    rw [(hln k).fin M' S h1 fun v hv => h3 v hv]
    exact Finset.sum_nonpos fun v _ => Real.log_nonpos (norm_nonneg _) (h2 v)
  have hZne : ∀ s : ℂ, ‖s‖ < R → Z s ≠ 0 := fun s hs h => by
    have := hZlow s hs
    rw [show (∫ g in {g | ∀ v ∉ S, NK v g}, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0) = Z s from rfl,
      h, norm_zero] at this
    exact absurd this (not_le.mpr (mul_pos hc (Real.exp_pos _)))
  refine ⟨fun s => ef s * ((s - s₀) * (J s + Ip s) + P) / Z s, ?_, ?_, ?_, ?_⟩
  · have hsub : {s : ℂ | 0 < s.re ∧ ‖s‖ < R} ⊆ {s | ‖s‖ < R} := fun s hs => hs.2
    have hsub2 : {s : ℂ | 0 < s.re ∧ ‖s‖ < R} ⊆ {s | 0 < s.re} := fun s hs => hs.1
    have hef : Differentiable ℂ ef := (differentiable_const _).mul
      (((differentiable_id.sub_const (κ : ℂ)).mul_const _).neg.cexp)
    refine DifferentiableOn.div ?_ (hZd.mono hsub) (fun s hs => hZne s hs.2)
    exact hef.differentiableOn.mul (((differentiable_id.sub_const s₀).differentiableOn.mul
      ((hJd.mono hsub2).add (hIdiff.mono hsub))).add_const P)
  · intro s hs1 hs2
    have hre : 0 < s.re := lt_trans (by positivity) hs1
    have hJ : ‖J s‖ ≤ K' * (1 + R) := by
      refine (hJb s hre).trans (mul_le_mul_of_nonneg_left ?_ hK')
      have : 1 / s.re < R := (one_div_lt hre hR0).mpr hs1
      linarith
    have hIp : ‖Ip s‖ ≤ |CI| := (hIbd s hs2).trans (le_abs_self _)
    have hsre : |s.re - κ| ≤ R + κ := by
      have h1 := Complex.abs_re_le_norm s
      rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
    have hef : ‖ef s‖ ≤ D := by
      have hδ0 : 0 < δ := Real.exp_pos _
      simp only [hefdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      rw [abs_of_pos hδ0, hD]
      apply mul_le_mul_of_nonneg_left _ hδ0.le
      apply Real.exp_le_exp.mpr
      have : (-((s - (κ : ℂ)) * (lnd (dg t : G k m) : ℂ))).re = -((s.re - κ) * lnd (dg t : G k m)) := by simp
      rw [this]
      calc -((s.re - κ) * lnd (dg t : G k m)) ≤ |(s.re - κ) * lnd (dg t : G k m)| := neg_le_abs _
        _ = |s.re - κ| * |lnd (dg t : G k m)| := abs_mul _ _
        _ ≤ (R + κ) * |lnd (dg t : G k m)| := mul_le_mul_of_nonneg_right hsre (abs_nonneg _)
    have hss : ‖s - s₀‖ ≤ R + ‖s₀‖ := (norm_sub_le _ _).trans (by linarith)
    have hnum : ‖(s - s₀) * (J s + Ip s) + P‖ ≤ Q * (1 + K') := by
      have h1 : ‖(s - s₀) * (J s + Ip s) + P‖ ≤ (R + ‖s₀‖) * (K' * (1 + R) + |CI|) + K' := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hP)
        rw [norm_mul]
        exact mul_le_mul hss ((norm_add_le _ _).trans (add_le_add hJ hIp)) (norm_nonneg _) (by positivity)
      refine h1.trans ?_
      have hA : 0 ≤ R + ‖s₀‖ := by positivity
      have hB : 0 ≤ (R + ‖s₀‖) * (1 + R) := by positivity
      have hC : 0 ≤ (R + ‖s₀‖) * |CI| := by positivity
      rw [hQ]; nlinarith [mul_nonneg hB hK', mul_nonneg hC hK']
    have hZs := hZlow s hs2
    have hZpos : 0 < c * Real.exp (Cz * ln M') := mul_pos hc (Real.exp_pos _)
    show ‖ef s * ((s - s₀) * (J s + Ip s) + P) / Z s‖ ≤ _
    rw [norm_div, norm_mul]
    calc ‖ef s‖ * ‖(s - s₀) * (J s + Ip s) + P‖ / ‖Z s‖ ≤ D * (Q * (1 + K')) / (c * Real.exp (Cz * ln M')) :=
          div_le_div₀ (by positivity) (mul_le_mul hef hnum (norm_nonneg _) hD0) hZpos hZs
      _ = D * Q / c * (1 + K') * Real.exp (-Cz * ln M') := by
          rw [neg_mul, Real.exp_neg]; field_simp
      _ ≤ max (D * Q / c) Cz * (1 + K') * Real.exp (-max (D * Q / c) Cz * ln M') := by
          have hm1 : D * Q / c ≤ max (D * Q / c) Cz := le_max_left _ _
          have hm2 : Cz ≤ max (D * Q / c) Cz := le_max_right _ _
          have he : Real.exp (-Cz * ln M') ≤ Real.exp (-max (D * Q / c) Cz * ln M') := by
            apply Real.exp_le_exp.mpr; nlinarith
          have h0 : 0 ≤ D * Q / c := by positivity
          have h1 : 0 ≤ 1 + K' := by linarith
          calc D * Q / c * (1 + K') * Real.exp (-Cz * ln M') ≤ max (D * Q / c) Cz * (1 + K') * Real.exp (-Cz * ln M') := by gcongr
            _ ≤ _ := by gcongr
  · intro s hs hs2
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hne : s - s₀ ≠ 0 := by
      intro h
      have := congrArg Complex.re (sub_eq_zero.mp h)
      rw [hs₀] at this; linarith
    obtain ⟨hTi, hTe⟩ := hT k m (fun g => a 0 g * b g) t (s - κ) hmeas hZ0
    have hint := hIint s hs
    have hint' := hTi.mp hint
    have hEp : HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹)
        ((∫ g, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0) / Z s) :=
      hE k m S t κ (fun g => a 0 g * b g) E s hmeas hZ0 hLoc hint' (hZne s hs2)
    have hJs : ∫ g in {g | lnd g < 0}, a 0 g * b g * exp ((s - κ) * lnd g) ∂qm k m 0 = J s + P / (s - s₀) := hJeq s hs
    have hsplit : ∫ g, a 0 g * b g * exp ((s - κ) * lnd g) ∂qm k m 0 = (J s + P / (s - s₀)) + Ip s := by
      rw [← hJs, ← integral_add_compl (measurableSet_lt hlm measurable_const) hint]
      have hc : {g : G k m | lnd g < 0}ᶜ = {g | 0 ≤ lnd g} := by ext g; simp
      rw [hc]
    have hTe' : ∫ g, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0 =
        (δ : ℂ) * exp (-((s - κ) * lnd (dg t : G k m))) * ∫ g, a 0 g * b g * exp ((s - κ) * lnd g) ∂qm k m 0 := hTe
    rw [hTe', hsplit] at hEp
    convert hEp using 1
    show ef s * ((s - s₀) * (J s + Ip s) + P) / Z s / (s - s₀) = _
    try simp only [hefdef]
    field_simp [hZne s hs2]
    ring
  · intro _ h hP0
    apply h
    simp [hP0]

end GeneralLinearForms.Proofs₂.RankinSelbergEulerFactorisation₂
