import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SmoothingAtScale

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Best
open DerivativeWords Fam KirillovConstruction BumpFunctionInduction
open SmoothVectorOrbitMap (Bump)

theorem mean {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] (μ : Measure Y) [FiniteDimensional ℝ Y] [BorelSpace Y]
    [μ.IsAddHaarMeasure] {δ : ℝ} (d0 : 0 < δ) : ∃ B : Y → ℂ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ (∀ x ∈ tsupport B, ‖x‖ ≤ δ) ∧
      ∀ (F : Y → AdelicBoundedContinuous k n) (Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ) a ε, Integrable (fun y => B y • F y) μ → (∀ y, ‖y‖ ≤ δ → ‖Λ (F y) - a‖ ≤ ε) → ‖Λ (∫ y, B y • F y ∂μ) - a‖ ≤ ε := by
  let β : ContDiffBump (0 : Y) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have sp : ∀ x ∈ tsupport (β.normed μ), ‖x‖ ≤ δ := fun x hx => mem_closedBall_zero_iff.1 (β.tsupport_normed_eq.le hx)
  refine ⟨fun y => β.normed μ y, ofRealCLM.contDiff.comp β.contDiff_normed, β.hasCompactSupport_normed.comp_left ofReal_zero,
    fun x hx => sp x (tsupport_comp_subset ofReal_zero _ hx), fun F Λ a ε i h => ?_⟩
  have ai : Integrable (β.normed μ) μ := β.integrable_normed
  rw [← Λ.integral_comp_comm i, ← one_smul ℝ a, ← one_mul ε, ← β.integral_normed (μ := μ), ← integral_smul_const, ← integral_mul_const,
    ← integral_sub (Λ.integrable_comp i) (ai.smul_const a)]
  refine norm_integral_le_of_norm_le (ai.mul_const ε) (.of_forall fun y => ?_)
  rw [map_smul, coe_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (β.nonneg_normed _)]
  by_cases c : β.normed μ y = 0
  · simp [c]
  · exact mul_le_mul_of_nonneg_left (h y (sp y (subset_tsupport _ c))) (β.nonneg_normed _)
theorem unit {t : EE k} (ht : ‖t‖ ≤ 1) {y : ArchimedeanMatrix₂ k (m + 1)} (hy : ‖y‖ ≤ 1 / 2) :
    ∃ g : GL (Fin (m + 1)) (EE k), g.val = tau t y ∧ ‖g.inv‖ ≤ 2 ∧ ‖g.val - 1‖ ≤ ‖y‖ := by
  have := FiniteDimensional.complete ℝ (ArchimedeanMatrix₂ k (m + 1))
  have a : ‖dl t * y‖ ≤ ‖y‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (DerivativeNormBounds.norm_lastDiag_le ht le_rfl))
  obtain ⟨g, e⟩ : ∃ g : GL (Fin (m + 1)) (EE k), g.val = 1 + dl t * y := ⟨Units.oneSub (-(dl t * y)) (by rw [norm_neg]; linarith), sub_neg_eq_add _ _⟩
  refine ⟨g, e, ?_, by rwa [e, add_sub_cancel_left]⟩
  have b := norm_sub_le 1 (dl t * y * g.inv)
  rw [← g.val_inv, ← sub_mul, g.val_inv, e, add_sub_cancel_right, one_mul, DerivativeNormBounds.norm_one_archimedeanMatrix] at b
  nlinarith [norm_mul_le (dl t * y) g.inv, norm_nonneg g.inv]
theorem tb {B : ArchimedeanMatrix₂ k (m + 1) → ℂ} (a : ContDiff ℝ ∞ B) (b : HasCompactSupport B) (c : ∀ x ∈ tsupport B, ‖x‖ ≤ 1 / 2) : IsBumpAtAllScales B := fun t ht =>
  ⟨a, b, fun x hx => ⟨(unit ht (c x hx)).imp fun _ h => h.1, fun _ => contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)⟩⟩
theorem mirabolic_of_eq_tau (x) (g : GL (Fin (m + 1)) (EE k)) (e : g.val = tau 0 x) : IsUnipotentFromRow m g := mirabolic_of_lastDiag_zero_mul (by rw [e, tau, add_sub_cancel_left, ← mul_assoc, lastDiag_mul_zero])
theorem near {a : GL (Fin m) (EE k) → ℂ} (c : Continuous a) (a1 : a 1 = 1) : ∃ δ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ g : GL (Fin (m + 1)) (EE k), IsUnipotentFromRow m g → ‖g.val - 1‖ ≤ δ →
    ‖psi (infiniteInclusion (lastEntry (LastColumnEntries g))) * a (MirabolicLeviPart g) - 1‖ ≤ 1 / 2 := by
  have := FiniteDimensional.complete ℝ (ArchimedeanMatrix₂ k (m + 1))
  obtain ⟨ε, e0, he⟩ := rad (k := k) m one_pos
  let β : ContDiffBump (lastRow₄ 1 : Fin (m + 1) → EE k) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have e : ∀ y h, stp (fun t => psi (infiniteInclusion t)) β a (RankinSelbergDefinitions.col m y * up m.le_succ h) = psi (infiniteInclusion (lastEntry y)) * a h := fun y h => by
    have := stepFunction_col_mul_up_mul_Sx (fun t => psi (infiniteInclusion t)) β a y h (x := lastRow₄ 1) (by rw [sg_lrow_one]; exact isUnit_one)
    rwa [Sx_lrow_one, mul_one, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), ofReal_one, one_mul] at this
  have e1 := e 0 1
  rw [ColumnsBlocksConjugation.col_zero, map_one, one_mul, lastEntry_zero, a1, mul_one, show psi (infiniteInclusion 0) = 1 from isCharacter_psi_arch.zero] at e1
  have h := ((continuous_stepFunction isCharacter_psi_arch.cont β.continuous (fun x hx => bump_unit β he hx) c).tendsto 1).eventually (Metric.closedBall_mem_nhds _ one_half_pos)
  rw [e1] at h
  replace h := eventually_comap.1 ((Units.isOpenEmbedding_val (R := ArchimedeanMatrix₂ k (m + 1))).isInducing.nhds_eq_comap 1 |>.ge h)
  obtain ⟨δ, d0, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨min δ (1 / 2), by positivity, min_le_right _ _, fun g q hg => ?_⟩
  rw [← e, ← (spec g q).1]
  exact mem_closedBall_iff_norm.1 (hd (mem_closedBall_iff_norm.2 (hg.trans (min_le_left _ _))) g rfl)

theorem seg [AdeleTopologyProperties k] (H : St_lie k) {V t} {Γ : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ} {c : ℝ} (hV : Spc V) (ht : ‖t‖ ≤ 1) (c0 : 0 ≤ c)
    (h : ∀ φ ∈ V, ∀ X, IsSmoothVector₃ φ → ‖Γ (der (dl t * X) φ)‖ ≤ c * ‖φ‖ * ‖X‖) {φ} (hφ : φ ∈ V) (s : IsSmoothVector₃ φ) {y} (hy : ‖y‖ ≤ 1 / 2) :
    ‖Γ (orb φ (tau t y)) - Γ φ‖ ≤ c * ‖φ‖ * 2 * ‖y‖ := by
  have := (convex_closedBall (0 : ArchimedeanMatrix₂ k (m + 1)) (1 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := c * ‖φ‖ * 2) (f := fun y => Γ (orb φ (tau t y)))
    (fun x hx => ((Γ.restrictScalars ℝ).hasFDerivAt.comp x (((at_unit s ((unit ht (mem_closedBall_zero_iff.1 hx)).imp fun _ h => h.1) 1).differentiableAt
      (by simp)).hasFDerivAt.comp x (tau_d t x))).hasFDerivWithinAt) (fun x hx => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => by
      obtain ⟨g, eg, b, -⟩ := unit ht (mem_closedBall_zero_iff.1 hx)
      show ‖Γ (fderiv ℝ (orb φ) (tau t x) (dl t * e))‖ ≤ _
      have := h _ ((hV.2 φ hφ).2 g) (e * g.inv) ((H.sm _ _ s).2.1 g)
      rw [(H.rt _ φ g _ s).1, mul_assoc g.inv, mul_assoc (dl t), mul_assoc e, g.inv_val, mul_one, ← (H.rt _ φ g _ s).2, eg] at this
      refine this.trans ?_
      rw [mul_assoc _ 2, mul_comm 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_rightTranslate_le₄ _ _) c0) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _)))
        (norm_nonneg _) (by positivity)) (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.2 hy)
  rwa [sub_zero, show orb φ (tau t 0) = φ by rw [tau, mul_zero, add_zero]; exact SmoothVectorOrbitMap.orb_one (pE k _) φ] at this

theorem best [MeasurableSpace (ArchimedeanMatrix₂ k (m + 1))] [IsBorelNormedSpace (ArchimedeanMatrix₂ k (m + 1))] (μ : Measure (ArchimedeanMatrix₂ k (m + 1))) [IsAdditiveHaar μ] [AdeleTopologyProperties k] (H : St_lie k) {B} (h : IsBumpAtAllScales B)
    (V : Submodule ℂ (AdelicBoundedContinuous k (m + 1))) (Λ : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ) : ∃ Γ : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ, (∀ φ ∈ V, IsSmoothVector₃ φ → Γ φ = Λ (fam μ B (tau 0) φ)) ∧
      ∀ r < ‖Γ‖, ∃ φ ∈ V, IsSmoothVector₃ φ ∧ ‖φ‖ < 1 ∧ r < ‖Γ φ‖ := by
  have h0 := h 0 (by simp)
  let p : Submodule ℂ (AdelicBoundedContinuous k (m + 1)) := ⟨⟨⟨{φ | φ ∈ V ∧ IsSmoothVector₃ φ}, fun a b => ⟨V.add_mem a.1 b.1, smoothVector_add₂ H a.2 b.2⟩⟩, V.zero_mem, smooth_zero_vector⟩,
    fun c _ a => ⟨V.smul_mem c a.1, smoothVector_smul₃ H a.2 c⟩⟩
  let f : p →ₗ[ℂ] AdelicBoundedContinuous k (m + 1) :=
    { toFun := fun φ => fam μ B (tau 0) φ
      map_add' := fun φ ψ => (congrArg (integral μ) (funext fun y => by simp only [orb]; split_ifs <;> simp)).trans
        (integral_add (integrable_bump_smul_orb μ h0 φ.2.2) (integrable_bump_smul_orb μ h0 ψ.2.2))
      map_smul' := fun c φ => (congrArg (integral μ) (funext fun y => by simp only [orb]; split_ifs <;> simp [smul_comm c])).trans (integral_smul c _) }
  obtain ⟨Γ, a, b⟩ := exists_extension_norm_eq p (Λ.comp (f.mkContinuous _ fun φ => int_le μ h0 fun _ _ => orb_le φ.1 _))
  refine ⟨Γ, fun φ c d => a ⟨φ, c, d⟩, fun r hr => ?_⟩
  obtain ⟨φ, c, d⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm _ (b ▸ hr)
  exact ⟨φ, φ.2.1, φ.2.2, c, by rwa [a]⟩
end Best

open Best DerivativeWords Fam KirillovConstruction BumpFunctionInduction in
theorem s_best (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_lie k → SobolevNormRules k → St_bump k → St_row k → St_best k := fun H N hb hr m => by
  obtain ⟨_, _, μ, _⟩ : ∃ (_ : MeasurableSpace (ArchimedeanMatrix₂ k (m + 1))) (_ : IsBorelNormedSpace (ArchimedeanMatrix₂ k (m + 1))) (μ : Measure (ArchimedeanMatrix₂ k (m + 1))), IsAdditiveHaar μ :=
    (fun (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] => show ∃ (_ : MeasurableSpace Y) (_ : IsBorelNormedSpace Y) (μ : Measure Y), IsAdditiveHaar μ by
      borelize Y
      exact ⟨_, inferInstance, .addHaar, inferInstance⟩) _
  obtain ⟨a, ρ, D, ha, hb⟩ := hb m m le_rfl 1 one_pos
  obtain ⟨b, E, hr⟩ := hr m
  obtain ⟨Λ, -, l1, l2, l3⟩ := lam (1 : G k (m + 1)) (map_one _)
  obtain ⟨δ, d0, d1, hd⟩ := near ha.cont ha.one
  obtain ⟨B, b1, b2, b3, b4⟩ := mean (k := k) (n := m + 1) μ d0
  have hB := tb b1 b2 fun x hx => (b3 x hx).trans d1
  have h0 := hB 0 (by simp)
  obtain ⟨F, F0, hF⟩ := flat μ H (ρ 0 + b) hB
  obtain ⟨J, J0, hJ⟩ : ∃ J, 0 ≤ J ∧ J = F * (|E| * (2 * |D 0|)) := ⟨_, by positivity, rfl⟩
  obtain ⟨B', c1, c2, c3, c4⟩ := mean (k := k) (n := m + 1) μ (δ := 1 / (8 * J + 2)) (by positivity)
  have e1 : 1 / (8 * J + 2) ≤ 1 / 2 := by gcongr; linarith
  have hB' := tb c1 c2 fun x hx => (c3 x hx).trans e1
  choose C C0 hC using fun r => smoothing_norm_bound μ H r _ hB'
  choose K K0 hK using nbP μ H N h0 mirabolic_of_eq_tau
  have i0 : ∀ r, 0 ≤ (∫ x, ‖B x‖ ∂μ) * (K r * C r) := fun r => mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg (K0 r) (C0 r))
  refine ⟨ρ 0, fun r => C r + (∫ x, ‖B x‖ ∂μ) * (K r * C r) + 4 * |D 0|, fun V l t hV hl ht t1 ⟨ψ, p1, p2, p3⟩ => ?_⟩
  obtain ⟨Γ, g1, g2⟩ := best μ H hB V Λ
  have dom : Dom (· ∈ V) (ρ 0) (2 * |D 0| * ‖Γ‖) := fun φ A hφ s n => by
    obtain ⟨φ', f1, f2, f3, f4⟩ := hb V φ hV hφ s
    have := b4 _ Λ (Λ φ) (1 / 2 * ‖Λ φ‖) (integrable_bump_smul_orb μ h0 f2) fun y hy => by
      obtain ⟨g, eg, -, e⟩ := unit (t := 0) (by simp) (hy.trans d1)
      have q := mirabolic_of_eq_tau y g eg
      rw [← eg, orb_unit, show RightTranslationOperator₂ (jE g) φ' = pE k _ g φ' from rfl]
      conv_lhs => rw [(spec g q).1, map_mul, mul_apply_eq_comp, l3 _ (pE k _ _ φ') (hV.2 _ ((hV.2 _ f1).2 _)).1 (ColumnsBlocksConjugation.columnUnipotent_col _ _).1, sup_col m.lt_succ_self, l2,
        f3 _ _ (map_one _), ← l1, ← mul_assoc, ← sub_one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hd g q (e.trans hy)) (norm_nonneg _)
    rw [← fam, ← g1 _ f1 f2] at this
    have n1 := Γ.le_opNorm_of_le ((norm_le_of_sobolevBound (f4 0 0 A (by simp) n)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (nonneg_of_sobolevBound n)))
    rw [← l1]
    linarith [norm_le_insert (Γ φ') (Λ φ)]
  have w0 : 0 < ‖Γ‖ := (norm_nonneg Γ).lt_of_ne fun e => by
    obtain ⟨A, hA⟩ := N.ex m (ρ 0) ψ p2
    have := dom ψ A p1 p2 (by simpa using (N.mono m _ _ 1 0 A A ψ hA le_rfl le_rfl (by simp)).2)
    exact p3 (by simpa [← e] using this)
  obtain ⟨φ, f1, f2, f3, f4⟩ := g2 (3 / 4 * ‖Γ‖) (by linarith)
  have k1 := c4 _ Γ (Γ φ) (1 / 4 * ‖Γ‖) (integrable_bump_smul_orb μ (hB' t t1) f2) fun y hy => by
    refine (seg H (c := J * ‖Γ‖) hV t1 (by positivity) (fun φ hφ X s => ?_) f1 f2 (hy.trans e1)).trans ?_
    · rw [g1 _ (H.mem _ V φ _ hV hφ s) ((H.sm _ _ s).1 _)]
      refine (hF V t (|E| * (2 * |D 0| * ‖Γ‖)) Λ hV t1 (by positivity) (fun φ hφ X A s hX n => ?_) φ hφ X s).trans_eq (by rw [hJ]; ring)
      have := nonneg_of_sobolevBound n
      rw [l1]
      exact (hr V l t _ _ hV hl ht (by positivity) dom φ hφ X A s hX n).trans (by gcongr; exact le_abs_self E)
    · rw [le_div_iff₀ (by positivity)] at hy
      calc _ ≤ J * ‖Γ‖ * 1 * 2 * ‖y‖ := by gcongr
        _ ≤ _ := by nlinarith [norm_nonneg y]
  rw [← fam] at k1
  have m1 := mem μ (b := B') (τ := tau t) hV f1
  have s1 := (sm μ H (hB' t t1) f2).1
  have n1 := fun r => wordNormBound_mono (hC r t φ t1 f2) le_rfl (mul_le_of_le_one_right (C0 r) f3.le)
  generalize fam μ B' (tau t) φ = w at k1 m1 s1 n1
  have k2 : 1 / 2 * ‖Γ‖ ≤ ‖Γ w‖ := by linarith [norm_le_insert (Γ w) (Γ φ)]
  have := abs_nonneg (D 0)
  refine ⟨w, m1, _, mem μ hV m1, s1, (sm μ H h0 s1).1, le_of_mul_le_mul_right (k2.trans ((Γ.le_opNorm w).trans_eq (mul_comm _ _))) w0,
    fun r => ⟨wordNormBound_mono (n1 r) le_rfl (by linarith [i0 r]), wordNormBound_mono (hK r B h0 le_rfl w t _ s1 t1 (n1 r)) le_rfl (by linarith [C0 r])⟩,
    fun φ A hφ s n => (dom φ A hφ s n).trans (mul_le_mul_of_nonneg_right ?_ (nonneg_of_sobolevBound n))⟩
  rw [← l1, ← g1 w m1 s1]
  nlinarith [mul_nonneg (add_nonneg (C0 0) (i0 0)) (norm_nonneg (Γ w))]

end GeneralLinearForms.Growth
