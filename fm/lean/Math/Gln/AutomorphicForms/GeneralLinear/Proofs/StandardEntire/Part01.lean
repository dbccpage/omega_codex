import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.StandardEntireFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.UniformDecay GeneralLinearForms.StandardEntire

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.St_trans → ReductionTheory.ReductionTheoryDef3 → RankinSelbergIntegrals.MellinIntegralSlabBound → RankinSelbergIntegrals.UnipotentCompactSetClopen → RankinSelbergIntegrals.TorusTranslationIntegrability → RankinSelbergIntegrals.GaugeBoundedProductIntegral → RankinSelbergIntegrals.RamifiedIntegralOfTestFamily → RankinSelbergIntegrals.EulerProductFromLocalFactors → StandardContinuationEstimate := by
  intro _ _ _ _ _ hm _ hom _ _ hT hI hZ hE k _ _ _ S a κ R hκ hR hcore
  obtain ⟨ε, hε0, hε2, hZε⟩ := hZ k 1 κ R one_pos hκ hR
  obtain ⟨t, ε', M, M', M₀, K, W₀, s₀, A, hε', hW₀, hs₀, hM', hF, hmeas, hLoc, hCont⟩ := hcore ε hε0
  have iz : ∀ {α : Type} (f : G k 1 → α), IsInvariantUnipotentTrivialColumns 0 f := fun f y g h => by
    rw [((hm _ 1).z0 y).2.2.2.1.1 (((hm _ 1).z0 y).2.2.1.1 h.1), one_mul]
  obtain ⟨c, Cz, hc, hCz, hZc⟩ := hZε t ε' 1 M₀ K W₀ 1 hε' hW₀ one_pos
  obtain ⟨CI, hCI⟩ := hI k 1 κ R M₀ K 1 one_pos hκ
  have hlm : Measurable (lnd : G k 1 → ℝ) := (hom k 1).lnd.1.measurable
  obtain ⟨hIint, hIdiff, -⟩ := hCI (A 0) (fun _ => 1) hF.ga (by simp) (by simpa using hmeas) (iz _)
  obtain ⟨hZd, hZlow⟩ := hZc S ε M M' A (fun _ => 1) 1 le_rfl hM' hF (by simp) (by simp) (by simp) (by simp)
    (by simpa using hmeas) (iz _) (iz _)
  simp only [mul_one] at hIint hIdiff hZd hZlow
  obtain ⟨N, hN⟩ := exists_nat_ge R
  obtain ⟨J, P, hJd, hJeq⟩ := hCont N
  set δ : ℝ := Real.exp (∑ i, (((1 : ℕ) : ℝ) - 1 - 2 * i.val) * ln (t i)) with hδ
  set Z : ℂ → ℂ := fun s => ∫ g in {g | ∀ v ∉ S, NK v g}, A 0 (dg t * g) * exp ((s - (κ : ℂ)) * lnd g) ∂qm k 1 0 with hZdef
  set Ip : ℂ → ℂ := fun s => ∫ g in {g | 0 ≤ lnd g}, A 0 g * exp ((s - (κ : ℂ)) * lnd g) ∂qm k 1 0 with hIpdef
  set ef : ℂ → ℂ := fun s => (δ : ℂ) * exp (-((s - (κ : ℂ)) * lnd (dg t : G k 1))) with hefdef
  have hZne : ∀ s : ℂ, ‖s‖ < R → Z s ≠ 0 := fun s hs h => by
    have := hZlow s hs
    rw [show (∫ g in {g | ∀ v ∉ S, NK v g}, A 0 (dg t * g) * exp ((s - (κ : ℂ)) * lnd g) ∂qm k 1 0) = Z s from rfl,
      h, norm_zero] at this
    exact absurd this (not_le.mpr (mul_pos hc (Real.exp_pos _)))
  refine ⟨s₀, hs₀, fun s => ef s * ((s - s₀) * (J s + Ip s) + P) / Z s, ?_, ?_⟩
  · have hef : Differentiable ℂ ef := (differentiable_const _).mul
      (((differentiable_id.sub_const (κ : ℂ)).mul_const _).neg.cexp)
    have hJ' : DifferentiableOn ℂ J {s | ‖s‖ < R} := hJd.mono fun s (hs : ‖s‖ < R) => by
      have := (abs_le.1 (Complex.abs_re_le_norm s)).1
      show -(N : ℝ) < s.re
      linarith
    refine DifferentiableOn.div ?_ hZd (fun s hs => hZne s hs)
    exact hef.differentiableOn.mul (((differentiable_id.sub_const s₀).differentiableOn.mul
      (hJ'.add hIdiff)).add_const P)
  · intro s hs hs2
    have hne : s - s₀ ≠ 0 := by
      intro h
      have := congrArg Complex.re (sub_eq_zero.mp h)
      rw [hs₀] at this; linarith
    obtain ⟨hTi, hTe⟩ := hT k 1 (A 0) t (s - (κ : ℂ)) hmeas (iz _)
    have hint := hIint s (by push_cast; exact hs)
    have hint' := hTi.mp hint
    have hEp : HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹)
        ((∫ g, A 0 (dg t * g) * exp ((s - (κ : ℂ)) * lnd g) ∂qm k 1 0) / Z s) :=
      hE k 1 S t κ (A 0) (fun v => eulerFactorPolynomial (a v)) s hmeas (iz _) hLoc hint' (hZne s hs2)
    have hJs := hJeq s hs
    have hsplit : ∫ g, A 0 g * exp ((s - (κ : ℂ)) * lnd g) ∂qm k 1 0 = (J s + P / (s - s₀)) + Ip s := by
      rw [← hJs, ← integral_add_compl (measurableSet_lt hlm measurable_const) hint]
      have hc : {g : G k 1 | lnd g < 0}ᶜ = {g | 0 ≤ lnd g} := by ext g; simp
      rw [hc]
    have hTe' : ∫ g, A 0 (dg t * g) * exp ((s - (κ : ℂ)) * lnd g) ∂qm k 1 0 =
        (δ : ℂ) * exp (-((s - (κ : ℂ)) * lnd (dg t : G k 1))) * ∫ g, A 0 g * exp ((s - (κ : ℂ)) * lnd g) ∂qm k 1 0 := hTe
    rw [hTe', hsplit] at hEp
    convert hEp using 1
    show ef s * ((s - s₀) * (J s + Ip s) + P) / Z s / (s - s₀) = _
    try simp only [hefdef]
    field_simp [hZne s hs2]
    try ring

end GeneralLinearForms.Proofs₂.StandardEntireFirstPart
