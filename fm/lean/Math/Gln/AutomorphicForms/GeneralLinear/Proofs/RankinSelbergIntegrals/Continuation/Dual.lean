import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.DualTail

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationDualIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability

variable {k : Type} [Field k] [NumberField k]

variable {p : ℕ}

theorem continuous_lastRow₇ : Continuous (lastRow₄ : G k (p + 1) → Fin (p + 1) → Ad k) := by
  have : (lastRow₄ : G k (p + 1) → Fin (p + 1) → Ad k) = fun g => g.val (Fin.last p) := funext lastRow_eq_val_last₃
  rw [this]
  exact (continuous_apply (Fin.last p)).comp (Units.continuous_val (M := Matrix (Fin (p + 1)) (Fin (p + 1)) (Ad k)))

theorem logNormDet_scalar_succ (hl : IdeleLogNormProperties k) (hA : MatApi (Ad k) (p + 1)) (M : (Ad k)ˣ) : lnd (blockScalarDiagonal (p + 1) M : G k (p + 1)) = (p + 1) * ln M := by
  have : (fun j : Fin (p + 1) => if j.val < p + 1 then M else 1) = fun _ => M := funext fun j => if_pos j.2
  rw [hA.dg.2.2.1, this, logNormDet_diagonal₂ hl hA]
  simp

theorem lastRow_mul_scalar₂ (hA : MatApi (Ad k) (p + 1)) (M : (Ad k)ˣ) (g : G k (p + 1)) (i : Fin (p + 1)) :
    lastRow₄ (g * blockScalarDiagonal (p + 1) M) i = lastRow₄ g i * M.val := by
  have : (fun j : Fin (p + 1) => if j.val < p + 1 then M else 1) = fun _ => M := funext fun j => if_pos j.2
  rw [hA.lrow, hA.dg.2.2.1, this]
  show (lastRow₄ g ᵥ* diagonal fun _ => M.val) i = _
  rw [vecMul_diagonal]

theorem num (B K σ x l C : ℝ) (q : ℝ) (hBK : 0 ≤ B * K) (hσ : 1 ≤ σ) (hx : x ≤ 0) (hl : l ≤ 0)
    (h1 : B * K * Real.exp σ ≤ C) (h2 : σ * q ≤ C) :
    B * K * Real.exp (-σ * (-x - 1 + q * l)) ≤ C * Real.exp (x - C * l) := by
  have e : -σ * (-x - 1 + q * l) = σ + (σ * x - σ * q * l) := by ring
  rw [e, Real.exp_add, ← mul_assoc]
  refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((by positivity : 0 ≤ B * K * Real.exp σ).trans h1)
  nlinarith [mul_nonneg (sub_nonneg.2 hσ) (neg_nonneg.2 hx), mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hl)]

variable [AdeleTopologyProperties k]

theorem measurable_Pr (hb : AdeleComponentProperties k) {m : ℕ} (N : ℕ) (M : (Ad k)ˣ) : Measurable (DecayWeightProduct N M : (Fin m → Ad k) → ℝ) :=
  Finset.measurable_prod _ fun i _ => (measurable_gz_adele hb N M).comp (measurable_pi_apply i)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.St_rep → ReductionTheory.St_unf → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_right → ReductionTheory.St_red → ReductionTheory.St_int → ReductionTheory.St_int0 →
    St_dual := by
  intro hb hl hm hrep hunf ho hright hred hi hi0 k _ _ _ m hm0
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  replace hb := hb k
  replace hl := hl k
  have hA := hm (Ad k) (p + 1)
  have hk := hm k (p + 1)
  replace ho := ho k (p + 1)
  have hC : 1 ≤ cR k (p + 1) := (hred k (p + 1)).1
  have hrep' : ∀ ξ : NonzeroVector k (p + 1), lastRow₄ (rep ξ.1) = ξ.1 := fun ξ => (hrep k (p + 1) (p + 1) le_rfl hm0).1 ξ.1 ξ.2
  obtain ⟨N, B, σ, hB, hσ, ht⟩ := tail ho hi hi0
  set K : ℝ := cR k (p + 1) ^ N with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨N, max (B * K * Real.exp σ) (σ * ((p : ℝ) + 1)), fun M x hM hx => ?_⟩
  have hlM : ln M ≤ 0 := by
    have := hl.le M 1 ⟨by rw [hM.1]; exact norm_one_archimedean_le_one₂, hM.2.1⟩
    simpa using this
  set x' : ℝ := -x - 1 + ((p : ℝ) + 1) * ln M with hx'
  set T : Set (G k (p + 1)) := {g | -lnd g ∈ Set.Icc x (x + 1)} with hT
  have hTm : MeasurableSet T := (isClosed_Icc.preimage ho.lnd.1.neg).measurableSet
  have hSm : ∀ z : ℝ, MeasurableSet {g : G k (p + 1) | lnd g ∈ Set.Icc z (z + 1)} := fun z =>
    (isClosed_Icc.preimage ho.lnd.1).measurableSet
  set f₁ : G k (p + 1) → ℝ≥0∞ := T.indicator fun g => ENNReal.ofReal (DecayWeightProduct N M (lastRow₄ g)) with hf₁
  set F₂ : G k (p + 1) → ℝ≥0∞ := T.indicator fun g => ∑' ξ : NonzeroVector k (p + 1), ENNReal.ofReal (DecayWeightProduct N M (ra ξ.1 ᵥ* g.val)) with hF₂
  set f₂ : G k (p + 1) → ℝ≥0∞ := {g | lnd g ∈ Set.Icc x' (x' + 1)}.indicator fun g => ENNReal.ofReal (DecayWeightProduct N 1 (lastRow₄ g)) with hf₂
  have mf₁ : Measurable f₁ := (((measurable_Pr hb N M).comp continuous_lastRow₇.measurable).ennreal_ofReal).indicator hTm
  have mf₂ : Measurable f₂ := (((measurable_Pr hb N 1).comp continuous_lastRow₇.measurable).ennreal_ofReal).indicator (hSm x')
  have mF₂ : Measurable F₂ := (Measurable.ennreal_tsum fun ξ => ((measurable_Pr hb N M).comp
    (continuous_const.matrix_vecMul Units.continuous_val).measurable).ennreal_ofReal).indicator hTm
  have if₁ : IsInvariantRationalUnipotentFromRow p f₁ := fun γ g hγ => by
    simp only [hf₁, hT, Set.indicator_apply, Set.mem_ofPred_eq, ho.lnd.2.1, ho.lnd.2.2, zero_add, lastRow_rational_mul₂ hA hk γ hγ]
  have if₂ : IsInvariantRationalUnipotentFromRow p f₂ := fun γ g hγ => by
    simp only [hf₂, Set.indicator_apply, Set.mem_ofPred_eq, ho.lnd.2.1, ho.lnd.2.2, zero_add, lastRow_rational_mul₂ hA hk γ hγ]
  have iF₂ : IsInvariantRationalUnipotentFromRow (p + 1) F₂ := fun γ g _ => by
    have e : ∀ ξ : NonzeroVector k (p + 1), ra ξ.1 ᵥ* (rat γ * g).val = ra (eqv γ ξ).1 ᵥ* g.val := fun ξ => by
      show _ = ra (ξ.1 ᵥ* γ.val) ᵥ* g.val
      rw [ra_vecMul_eq_ra_vecMul_rat, vecMul_vecMul]; rfl
    simp only [hF₂, hT, Set.indicator_apply, Set.mem_ofPred_eq, ho.lnd.2.1, ho.lnd.2.2, zero_add, e]
    rw [(eqv γ).tsum_eq fun ξ : NonzeroVector k (p + 1) => ENNReal.ofReal (DecayWeightProduct N M (ra ξ.1 ᵥ* g.val))]
  have s1 : ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ∑' ξ : NonzeroVector k (p + 1), ENNReal.ofReal (∏ i, gz N M ((g.inv *ᵥ ra ξ.1) i))
      ∂qm k (p + 1) (p + 1) = ∫⁻ g, F₂ (transposeInverse₃ g) ∂qm k (p + 1) (p + 1) := by
    rw [← lintegral_indicator (hSm x)]
    congr 1; funext g
    have e : ∀ ξ : NonzeroVector k (p + 1), ra ξ.1 ᵥ* (transposeInverse₃ g).val = g.inv *ᵥ ra ξ.1 := fun ξ => vecMul_transpose _ _
    simp only [hF₂, hT, Set.indicator_apply, Set.mem_ofPred_eq, logNormDet_inverseTranspose hl, neg_neg, e, DecayWeightProduct]
  have s2 := (hright k (p + 1) (p + 1) F₂ mF₂ iF₂).2 le_rfl
  have s3 : ∀ g, F₂ g = ∑' ξ : NonzeroVector k (p + 1), f₁ (rat (up le_rfl (rep ξ.1)) * g) := fun g => by
    simp only [hf₁, hF₂, hT, Set.indicator_apply, Set.mem_ofPred_eq, ho.lnd.2.1, ho.lnd.2.2, zero_add, lastRow_rat_up_mul_eq_ra_vecMul hA hk, hrep']
    split_ifs
    · rfl
    · simp
  have s4 := (hunf k (p + 1) (p + 1) le_rfl hm0).1 f₁ mf₁ if₁
  have s5 : ∀ g, f₂ (g * blockScalarDiagonal (p + 1) M) = f₁ g := fun g => by
    have e : DecayWeightProduct N 1 (lastRow₄ (g * blockScalarDiagonal (p + 1) M)) = DecayWeightProduct N M (lastRow₄ g) := by
      unfold DecayWeightProduct
      exact Finset.prod_congr rfl fun i _ => by rw [lastRow_mul_scalar₂ hA, gauge_one_mul_eq_gauge N M hM.1]
    have e2 : lnd g + ((p : ℝ) + 1) * ln M ∈ Set.Icc x' (x' + 1) ↔ -lnd g ∈ Set.Icc x (x + 1) := by
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simp only [hf₁, hf₂, hT, Set.indicator_apply, Set.mem_ofPred_eq, ho.lnd.2.1, logNormDet_scalar_succ hl hA, e, e2]
  have s6 := (hright k (p + 1) p f₂ mf₂ if₂).1 (blockScalarDiagonal (p + 1) M)
  have s7 : ∫⁻ g, f₂ g ∂qm k (p + 1) p = ∫⁻ g in {g | lnd g ∈ Set.Icc x' (x' + 1)}, ‖AA (p := p) N g‖ₑ ∂qm k (p + 1) p := by
    rw [hf₂, lintegral_indicator (hSm x')]
    congr 1; funext g
    rw [← ofReal_norm, AA, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_Pr _ _ _)]
  simp only [s5] at s6
  simp only [← s3] at s4
  rw [s1, s2, ← s4]
  show ∫⁻ g, f₁ g ∂qm k (p + 1) p ≤ _
  rw [s6, s7]
  refine (ht K x' _ (dualTail_function_invariant hA hk N) (Ga_AA_of_one_le_cR hb hA hC N)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact num B K σ x (ln M) _ _ (by positivity) hσ hx hlM (le_max_left _ _) (le_max_right _ _)

end GeneralLinearForms.Proofs₂.ContinuationDualIntegral
