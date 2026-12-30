import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

theorem stepS (hpsi : St_psi) (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (h3 : CoefficientColumnMeanZero) (h4 : CoefficientFourierRelation) (hP : ProductOfCoefficientTowers)
    (hh : St_half) (hM : TowerCharacterTwist) (hloc : PairIntegrandLocalFactors) (X : Dat k k) (hι : X.ι = RingHom.id _) (hc : X.c = 1) (D : (Ad k)ˣ)
    (hD : IsDif D) (h : m < n) (h0 : 0 < m) (S : Finset (Pl k)) (t' : Fin n → (Ad k)ˣ) (hBS : Base 1 D (S : Set (Pl k)) t')
    (η η' : (Ad k)ˣ →* ℂ) (A B : Sys k) (φ' : AdelicBoundedContinuous k m) (hIn : In η' (S : Set (Pl k)) B φ') (w : AdelicBoundedContinuous k n) (hw : IsCuspidalFunction₂ w)
    (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (hχ : IsChar χ) (hch : ∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v))
    (hAB : ∀ v ∉ S, (A v).prod ≠ 0 ∧ (B v).prod ≠ 0) (ε ε' : ℝ) (M M' M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (W₀ : ℂ)
    (hfam : Fam S (t' ∘ Fin.castLE h.le) ε ε' M M' M₀ K W₀ (fun p g => co 1 p w (up h.le g))) (hW₀ : W₀ ≠ 0) (hε' : 0 < ε')
    (hwhi : Whi X h.le η S A (t' ∘ Fin.castLE h.le) t' fun g => co 1 0 w (up h.le g))
    (hW' : co (-1) 0 φ' (dg (t' ∘ Fin.castLE h.le)) ≠ 0) (CB l : ℝ)
    (hwb : ∀ g : G k m, ‖co 1 m w (up h.le g)‖ ≤ CB * Real.exp (n * lnd g - CB * l)) (C3 : ℝ)
    (hC3 : ∀ (A : ℕ → G k m → ℂ) (Θ : G k m → ℂ) (κ K : ℝ) s₀, Tow A → HasAllGauges A →
      Rel m le_rfl Θ (A (m - 1)) → Measurable Θ → IsInvariantRationalUnipotentFromRow m Θ → 0 ≤ K → (∀ g, lnd g ≤ 0 → ‖Θ g‖ ≤ K * Real.exp (κ * lnd g)) →
      Cont (A 0) κ s₀ 0 (C3 * K)) (s₀ : ℂ) :
    0 ≤ CB ∧ Measurable (AA h.le w φ' χ 0) ∧ IsInvariantUnipotentTrivialColumns 0 (AA h.le w φ' χ 0) ∧ IsInvariantUnipotentTrivialColumns 0 (fun g : G k m => ‖co 1 0 w (up h.le g)‖) ∧
    Loc S (t' ∘ Fin.castLE h.le) (((n : ℝ) - m) / 2) (AA h.le w φ' χ 0) (fun v Y => eulerFactorPolynomial (ten (A v) (B v)) (e v * Y)) ∧
    Cont (AA h.le w φ' χ 0) (((n : ℝ) - m) / 2) s₀ 0 (C3 * (CB * Real.exp (CB * -l) * ‖φ'‖)) := by
  have hφ : IsCuspidalFunction₂ φ' := hIn.1
  have hT := tow hm h3 hP hh hM h.le w φ' χ hw hφ hχ
  have hz : ∀ y : G k m, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ (0 + 1) y := fun y hy => (((hm (Ad k) m).z0 y).2.2.1).1 ((((hm (Ad k) m).z0 y).2.1).2 hy)
  obtain ⟨hCB, hbd⟩ := th_bd h.le w φ' χ hχ CB l hwb
  refine ⟨hCB, hT.meas 0 h0, fun y g hy => hT.invariantZ 0 h0 y g (hz y hy), fun y g hy => ?_, ?_, ?_⟩
  · show ‖co 1 0 w (up h.le (y * g))‖ = ‖co 1 0 w (up h.le g)‖
    have := (half_coefficients_cusp_upperBlock hh h.le w hw).unipotentEquivariant 0 h0 y g (hz y hy)
    rw [this, norm_mul, (hpsi k).2.1, one_mul]
  · have ha : (fun g : G k m => co 1 0 w (up h.le g)) (dg (t' ∘ Fin.castLE h.le)) ≠ 0 := by
      have := hfam.low 1 (near_one _ hε'.le _)
      rw [mul_one] at this
      intro h0'
      have h5 : ‖co 1 0 w (up h.le (dg (t' ∘ Fin.castLE h.le)))‖ = 0 := by rw [norm_eq_zero]; exact h0'
      have h6 : 0 < ‖W₀‖ := norm_pos_iff.2 hW₀
      linarith
    exact hloc k m n h.le X η η' χ S A B (t' ∘ Fin.castLE h.le) t' D e _ φ' h0 hι hD hwhi hIn (by rw [hc]; exact hBS)
      (base_res h.le hBS) (fun v hv => ⟨hch v hv, hAB v hv⟩) ha hW'
  · refine hC3 (AA h.le w φ' χ) (RestrictedProductIntegrand h.le w φ' χ) _ _ s₀ hT ?_ (rel hm h1 h4 h h0 w φ' χ hw hφ hχ)
      (th_meas h1 h.le w φ' χ hχ) (th_inv hm h2 h.le w φ' χ hw hφ hχ) (by positivity) hbd
    exact hasAllGauges_mul_of_norm_le (Kb := ‖φ'‖) hfam.gall fun p g => by
      rw [norm_mul, hχ.abs, mul_one]; exact co_le h1 _ _ _ _

end GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
