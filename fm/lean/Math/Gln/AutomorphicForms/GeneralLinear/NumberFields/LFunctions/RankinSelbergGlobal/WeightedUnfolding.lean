import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Pairs.Unfold
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergIntegrals (HasAllGauges)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m : ℕ}

variable {A : ℕ → G K m → ℂ} {Θ : G K m → ℂ}
theorem measurable_logNormDet : Measurable (lnd : G K m → ℝ) := (reduction_theory_aux_two K m).lnd.1.measurable
theorem logNormDet_rational_mul (γ : GL (Fin m) K) (g : G K m) : lnd (rat γ * g) = lnd g := by rw [(reduction_theory_aux_two K m).lnd.2.1, (reduction_theory_aux_two K m).lnd.2.2, zero_add]

theorem int_zero (hm : 0 < m) (hT : Tow A) (hG : HasAllGauges A) {s : ℂ} (hs : (m : ℝ) < s.re) : Integrable (fun g => A 0 g * exp (s * lnd g)) (qm K m 0) := by
  obtain ⟨N, hN⟩ := reduction_theory_aux_ten K m s.re hs
  obtain ⟨M, K0, hga⟩ := hG 0 hm N
  obtain ⟨B, -, hB⟩ := hN M
  have hb := hB K0 (A 0) hga fun γ g hγ => congrArg norm (hT.invq 0 hm γ g hγ)
  have := measurable_logNormDet (K := K) (m := m)
  refine ⟨((hT.meas 0 hm).mul (by fun_prop)).aestronglyMeasurable, lt_of_le_of_lt (Eq.trans_le ?_ hb) ENNReal.ofReal_lt_top⟩
  simp only [enorm_mul, Proofs₂.UnfoldingAlongTowerProof.enorm_exp_mul_ofReal]

theorem int_pos (hT : Tow A) (hG : HasAllGauges A) {p : ℕ} (h0 : 0 < p) (hp : p < m) : IntegrableOn (A p) {g | 0 ≤ lnd g} (qm K m p) := by
  obtain ⟨N, hN⟩ := reduction_theory_aux_seven K m p h0 hp.le
  obtain ⟨M, K0, hga⟩ := hG p hp N
  obtain ⟨B, -, hB⟩ := hN M
  refine ⟨(hT.meas p hp).aestronglyMeasurable, ?_⟩
  have e : {g : G K m | 0 ≤ lnd g} ⊆ ⋃ j : ℕ, {g | lnd g ∈ Set.Icc (j : ℝ) (j + 1)} := fun g hg =>
    Set.mem_iUnion.2 ⟨⌊lnd g⌋₊, Nat.floor_le hg, (Nat.lt_floor_add_one _).le⟩
  refine lt_of_le_of_lt ((lintegral_mono_set e).trans ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun j => hB K0 j _ (hT.invq p hp) hga))) (Summable.tsum_ofReal_lt_top ?_)
  refine Summable.mul_left _ ?_
  have : (p : ℝ) < m := by exact_mod_cast hp
  simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.2 (show -((m : ℝ) - p) < 0 by linarith)

variable {w : ℝ → ℂ} {τ : ℝ}
theorem int_weight (hT : Tow A) (hG : HasAllGauges A) (hw : Measurable w) (hτ : m < τ) (h1 : ∀ x, ‖w x‖ ≤ Real.exp (τ * x)) (h2 : ∀ x, 0 ≤ x → ‖w x‖ ≤ 1) (p : ℕ) (hp : p < m) :
    Integrable (fun g => A p g * w (lnd g)) (qm K m p) := by
  have hl := measurable_logNormDet (K := K) (m := m)
  rcases p.eq_zero_or_pos with rfl | h0
  · exact Proofs₂.LocalZetaIntegrableProduct.int_dom hl (int_zero hp hT hG (s := τ) hτ) (hw.comp hl) fun _ => h1 _
  have a : IntegrableOn (fun g => A p g * w (lnd g)) {g | lnd g < 0} (qm K m p) := Proofs₂.LocalZetaIntegrableProduct.int_dom hl
    (Proofs₂.UnfoldingAlongTowerProof.integ reduction_theory_aux_two reduction_theory_aux_seven reduction_theory_aux_ten rankinSelbergIntegrals_mel_holds A τ hT hG hτ p hp) (hw.comp hl) fun _ => h1 _
  have b : IntegrableOn (fun g => A p g * w (lnd g)) {g | 0 ≤ lnd g} (qm K m p) :=
    Integrable.mul_bdd (int_pos hT hG h0 hp) (hw.comp hl).aestronglyMeasurable ((ae_restrict_iff' (measurableSet_le measurable_const hl)).2 (.of_forall fun g hg => h2 _ hg))
  rw [← integrableOn_univ]
  exact (a.union b).mono_set fun g _ => lt_or_ge (lnd g) 0

theorem unfold (hm : 0 < m) (hT : Tow A) (hG : HasAllGauges A) (hR : Rel m le_rfl Θ (A (m - 1))) (hw : Measurable w) (hτ : m < τ) (h1 : ∀ x, ‖w x‖ ≤ Real.exp (τ * x)) (h2 : ∀ x, 0 ≤ x → ‖w x‖ ≤ 1) :
    ∫ g, A 0 g * w (lnd g) ∂qm K m 0 = ∫ g, Θ g * w (lnd g) ∂qm K m m := by
  have hI := int_weight hT hG hw hτ h1 h2
  have hm1 : m - 1 < m := by omega
  rw [← s_Rw_St_chain K m A w hT hw hI]
  refine ((everyPlace_unf_holds K m m le_rfl hm).2 (fun g => Θ g * w (lnd g)) (fun g => A (m - 1) g * w (lnd g)) ((hT.meas _ hm1).mul (hw.comp measurable_logNormDet)) (fun γ g hγ => ?_) (hI _ hm1) fun g hs => ?_).2.symm
  · simp only [hT.invq _ hm1 γ g hγ, logNormDet_rational_mul]
  · simp only [logNormDet_rational_mul] at hs ⊢
    by_cases h0 : w (lnd g) = 0
    · simp only [h0, mul_zero]; exact hasSum_zero
    · refine (hR g ((hs.mul_right ‖w (lnd g)‖⁻¹).congr fun ξ => ?_)).mul_right _
      rw [norm_mul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), mul_one]

theorem integral_comp_transposeInv (h : Measurable Θ) (hi : IsInvariantRationalUnipotentFromRow m Θ) : ∫ g, Θ (transposeInverse₃ g) ∂qm K m m = ∫ g, Θ g ∂qm K m m := by
  have := (reduction_theory_aux_one _ _ (qm K m m) (qm K m m) (fun g => Θ (transposeInverse₃ g)) Θ 1 one_pos (h.comp (everyPlace_unim_holds K m).2.1.measurable) h fun f hf _ => by
    rw [ENNReal.ofReal_one, one_mul]
    exact (reduction_theory_right_statement K m m (fun g => f (Θ g)) (hf.comp h) fun γ g hγ => congrArg f (hi γ g hγ)).2 le_rfl).2
  simpa using this

end GeneralLinearForms.Pairs.Unfold
