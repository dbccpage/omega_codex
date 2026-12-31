import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.IntegrandFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowBlockIntegralFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl

theorem pw2 (hb : St_bas) {m : ℕ} {ρ : ℝ} {t : v.adicCompletion k} (t1 : ‖t‖ ≤ 1) {f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hf : HasLevelAlong v (MonoidHom.id _) t f) {R : ℝ} (R0 : 0 ≤ R) (hρR : ρ ≤ R)
    (hPt : ∀ u : Fin m → v.adicCompletion k, (∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ) → ∀ j, ‖u j‖ ≤ ‖t‖) (e : ℤ) (τ : v.adicCompletion k) (x : Mx m (v.adicCompletion k)) (u : Fin m → v.adicCompletion k) (V : ℂ) :
    AA v m R f e τ x u * (if (∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ) ∧ ‖τ‖ ≤ R then V else 0) = if (∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ) then FirstRowUnfoldedIntegrand v m R f e (τ, x) * V else 0 := by
  by_cases hP : ∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ
  · rw [if_pos hP]
    have e1 : (if h : τ ≠ 0 ∧ IsUnit (of x) then f (blockScalarDiagonal 1 (Units.mk0 τ h.1) * lo (Nat.add_comm 1 m) h.2.unit * Lw u) else 0) =
        if h : τ ≠ 0 ∧ IsUnit (of x) then f (blockScalarDiagonal 1 (Units.mk0 τ h.1) * lo (Nat.add_comm 1 m) h.2.unit) else 0 := by
      by_cases h : τ ≠ 0 ∧ IsUnit (of x)
      · rw [dif_pos h, dif_pos h]; exact hf _ (Lw_mem_Kl_of_norm_le hb t1 (hPt u hP)) _
      · rw [dif_neg h, dif_neg h]
    have e2 : (‖of x *ᵥ u‖ ≤ R ∧ ‖x‖ ≤ R) ↔ ‖x‖ ≤ R := by
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [pi_norm_le_iff_of_nonneg R0]
      intro i
      refine norm_sum_le_ultrametric (hb k) _ _ R0 fun j _ => (hP j (x i j) (((norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)).trans h)).trans hρR
    unfold AA FirstRowUnfoldedIntegrand TruncatedTraceCharacter₂
    rw [e1]
    have e3 : ((∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ) ∧ ‖τ‖ ≤ R) ↔ ‖τ‖ ≤ R := and_iff_right hP
    simp only [e2, e3]
    by_cases c1 : Valued.v (τ * (of x).det) = WithZero.exp (-e) <;> by_cases c2 : ‖τ‖ ≤ R <;> by_cases c3 : ‖x‖ ≤ R <;> simp only [c1, c2, c3, if_true, if_false] <;> ring
  · rw [if_neg hP, if_neg (fun h => hP h.1), mul_zero]

theorem main : FirstRowChangeOfVariables → CharacterIntegralTruncatedRow → FirstRowIntegrandIntegrable → MeasureBetweenBallsPosFinite → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.St_chr → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → FirstRowOperatorRadicalInvariant := by
  intro h2 h3 h4 h5 hlc hchr hb _ _ k _ _ v μ _ m t t0 t1
  obtain ⟨ρ, hχ⟩ := hchr k v
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI : SigmaFinite (muM μ m m) := by unfold muM; infer_instance
  have tn : 0 < ‖t‖ := norm_pos_iff.2 t0
  have ti : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ tn).2 t1
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (ρ / ‖t‖) ti
  filter_upwards [h3 k v μ m _ ρ hχ, eventually_ge_atTop ρ, eventually_ge_atTop (‖t⁻¹‖ ^ N)] with R r3 hρR hs
  have R0 : 0 < R := hχ.pos.trans_le hρR
  have hPt : ∀ u : Fin m → v.adicCompletion k, (∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ) → ∀ j, ‖u j‖ ≤ ‖t‖ := by
    intro u hu j
    have a1 := hu j (t⁻¹ ^ N) (by rw [norm_pow]; exact hs)
    rw [norm_mul, norm_pow] at a1
    have a2 : ρ ≤ ‖t⁻¹‖ ^ N * ‖t‖ := (div_le_iff₀ tn).1 hN.le
    exact le_of_mul_le_mul_left (a1.trans a2) (pow_pos (zero_lt_one.trans ti) N)
  have VR := h5 k v μ m {r | ‖r‖ ≤ R} R R R0 subset_rfl subset_rfl
  have VP := h5 k v μ m {u | ∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ} (ρ / R) ‖t‖ (div_pos hχ.pos R0)
    (fun u hu j s hs' => by
      rw [norm_mul]
      calc ‖s‖ * ‖u j‖ ≤ R * (ρ / R) := mul_le_mul hs' ((norm_le_pi_norm u j).trans hu) (norm_nonneg _) R0.le
        _ = ρ := by field_simp)
    (fun u hu => (pi_norm_le_iff_of_nonneg tn.le).2 (hPt u hu))
  have hPm : MeasurableSet {u : Fin m → v.adicCompletion k | ∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ} := by
    have : {u : Fin m → v.adicCompletion k | ∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ} = ⋂ j, ⋂ s, ⋂ (_ : ‖s‖ ≤ R), {u | ‖s * u j‖ ≤ ρ} := by
      ext u; simp
    rw [this]
    exact (isClosed_iInter fun j => isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).measurableSet
  refine ⟨(((Measure.pi fun _ : Fin m => μ) {u | ∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ}).toReal : ℂ) * (((Measure.pi fun _ : Fin m => μ) {r | ‖r‖ ≤ R}).toReal : ℂ),
    mul_ne_zero (ofReal_ne_zero.2 VP.ne') (ofReal_ne_zero.2 VR.ne'), fun f hf inv e => ?_⟩
  obtain ⟨iG, eG⟩ := h2 k v μ m (fun x => ex0 f x * restrictToDetValuation e (TruncatedTraceCharacter₂ v (m + 1) R) x) (h4 k v μ (m + 1) t R e f t0 R0 hf)
  have e0 : LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (m + 1) R)) f 1 = ∫ x, ex0 f x * restrictToDetValuation e (TruncatedTraceCharacter₂ v (m + 1) R) x ∂muM μ (m + 1) (m + 1) := by
    unfold LocalMatrixIntegral; simp only [one_mul, MonoidHom.id_apply]
  rw [e0, eG, integral_prod _ iG, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [iG.prod_right_ae] with p ip
  rw [integral_prod _ ip]
  have e1 : ∀ u : Fin m → v.adicCompletion k, ∫ r : Fin m → v.adicCompletion k, (‖(of p.2).det‖ : ℂ) * (ex0 f (bk (p.1 + r ⬝ᵥ u) r (of p.2 *ᵥ u) p.2) * restrictToDetValuation e (TruncatedTraceCharacter₂ v (m + 1) R) (bk (p.1 + r ⬝ᵥ u) r (of p.2 *ᵥ u) p.2)) ∂(Measure.pi fun _ => μ) =
      Set.indicator {u : Fin m → v.adicCompletion k | ∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ} (fun _ => FirstRowUnfoldedIntegrand v m R f e p * (((Measure.pi fun _ : Fin m => μ) {r | ‖r‖ ≤ R}).toReal : ℂ)) u := by
    intro u
    simp only [pw hχ inv R0.le]
    rw [integral_const_mul, r3 p.1 u, pw2 hb t1.le hf R0.le hρR hPt]
    simp [Set.indicator]
  simp only [e1]
  rw [integral_indicator_const _ hPm]
  simp only [Measure.real, Complex.real_smul]
  ring

end GeneralLinearForms.Proofs₂.RowBlockIntegralFirstPart
