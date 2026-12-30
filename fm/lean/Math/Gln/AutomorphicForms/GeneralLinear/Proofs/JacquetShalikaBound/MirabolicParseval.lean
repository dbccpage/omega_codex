import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.ExtendedParseval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicParsevalIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence (AdelicCharacterRules ps_of psi_zero towerCondition_mono mirabolic_zs qs_upperLeft_inclusion cont_col rat_col lastRow_rational_eq)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem co_cont (h1 : St_co1) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) : Continuous (co c p φ) := by
  obtain ⟨L, _, hL⟩ := (h1 k n c).clm p
  rw [← hL φ]; exact (L φ).continuous

theorem step (hψ : St_psi) (hav : St_avg) (hmat : St_mat) (hrep : St_rep) (hom : ReductionTheoryDef3) (hunf : St_unf) (h1 : St_co1) (h2 : St_co2)
    (h3 : CoefficientColumnMeanZero) (hP : AdelicParsevalIdentity) (hE : ColumnAveragingUnderIntegral) (φ : AdelicBoundedContinuous k n) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞) (hφ : IsCuspidalFunction₂ φ)
    (hw : Measurable w) (hρ : Measurable ρ) (p : ℕ) (h0 : 0 < p) (hp : p < n) :
    ∫⁻ g, ff (co 1 (p - 1) φ) w ρ g ∂qm k n (p - 1) = ∫⁻ g, ff (co 1 p φ) w ρ g ∂qm k n p := by
  have ho := hom k n
  have hm := hmat (Ad k) n
  have hk := hmat k n
  have hn : 0 < n := by omega
  have i2 := h2 k n 1 φ hφ.1
  have hz : ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → ‖co 1 p φ (y * g)‖ₑ = ‖co 1 p φ g‖ₑ := by
    intro y g hy
    rw [(i2 p).2.1 y g hy, enorm_mul, ← ofReal_norm, (hψ k).2.1, ENNReal.ofReal_one, one_mul]
  rw [(hunf k n p hp.le h0).1 _ (measurable_parsevalIntegrand ho _ w ρ (co_cont h1 1 _ φ) hw hρ) (InvQ_ff_of_InvQ ho hm hk _ w ρ (by omega) (i2 (p - 1)).1),
    hE k n p _ hp (measurable_parsevalIntegrand ho _ w ρ (co_cont h1 1 _ φ) hw hρ) (InvQ_ff_of_InvQ ho hm hk _ w ρ hp (i2 p).1) (InvZ_ff_of_enorm_invariant ho hm hn _ w ρ hz)]
  refine lintegral_congr fun g => ?_
  set F : (Fin p → Ad k) → ℂ := fun x => co 1 p φ (col p x * g) with hF
  have cF : Continuous F := (co_cont h1 1 p φ).comp (cont_col.mul continuous_const)
  have pF : Per F := by
    intro ξ x
    show co 1 p φ (col p (ra ξ + x) * g) = co 1 p φ (col p x * g)
    rw [(hm.col p (ra ξ) x).2.1, ← rat_col hk, mul_assoc]
    exact (i2 p).1 _ _ (mirabolic_zs hk (hk.col p ξ ξ).1)
  have z : cf F 0 = 0 := by
    have : ∀ x : Fin p → Ad k, ra (0 : Fin p → k) ⬝ᵥ x = 0 := fun x => by simp [ra, dotProduct]
    unfold cf
    simp only [this, psi_zero (ps_of hψ), map_one, mul_one]
    exact h3 k n 1 φ hφ p g h0 hp
  have cfe : ∀ ξ : NonzeroVector k p, cf F ξ.1 = co 1 (p - 1) φ (rat (up hp.le (rep ξ.1)) * g) := by
    intro ξ
    have := (i2 p).2.2 hp (rep ξ.1) g h0
    rw [(hrep k n p hp.le h0).1 ξ.1 ξ.2] at this
    rw [← this]
    simp only [cf, hF, map_one, one_mul]
  have e1 : ∀ ξ : NonzeroVector k p, ff (co 1 (p - 1) φ) w ρ (rat (up hp.le (rep ξ.1)) * g) = ‖cf F ξ.1‖ₑ ^ 2 * (w (lastRow₄ g) * ρ (lnd g)) := fun ξ => by
    rw [ff_mul_eq_enorm_sq_mul ho hm hn _ w ρ _ g (lowerRowsStabilizer_rational hk (towerCondition_mono (by omega) (qs_upperLeft_inclusion hk (hmat k p) hp.le _))) (ho.lnd.2.2 _), cfe]
  have e2 : ∀ x : Fin p → Ad k, ff (co 1 p φ) w ρ (RankinSelbergDefinitions.col p x * g) = ‖F x‖ₑ ^ 2 * (w (lastRow₄ g) * ρ (lnd g)) := fun x =>
    ff_mul_eq_enorm_sq_mul ho hm hn _ w ρ _ g (mirabolic_zs hm (hm.col p x x).1) (logNormDet_eq_zero_of_unipotent ho hm _ (hm.col p x x).1.1)
  simp only [e1, e2]
  rw [ENNReal.tsum_mul_right, lintegral_mul_const _ (cF.enorm.measurable.pow_const 2), extended_parseval hP hav F cF pF z]

theorem top (hmat : St_mat) (hrep : St_rep) (hom : ReductionTheoryDef3) (hunf : St_unf) (h1 : St_co1)
    (φ : AdelicBoundedContinuous k n) (w : (Fin n → Ad k) → ℝ≥0∞) (ρ : ℝ → ℝ≥0∞) (hn : 0 < n) (hφ : IsCuspidalFunction₂ φ) (hw : Measurable w) (hρ : Measurable ρ) :
    ∫⁻ g, ff (co 1 (n - 1) φ) w ρ g ∂qm k n (n - 1) =
      ∫⁻ g, ‖φ g‖ₑ ^ 2 * (∑' ξ : NonzeroVector k n, w (ra ξ.1 ᵥ* g.val)) * ρ (lnd g) ∂qm k n n := by
  have ho := hom k n
  have hm := hmat (Ad k) n
  have hk := hmat k n
  have iq : IsInvariantRationalUnipotentFromRow (n - 1) (φ : G k n → ℂ) := fun γ g _ => hφ.1 γ g (hk.z0 γ).2.2.2.2.1
  rw [(h1 k n 1).top (n - 1) φ (by omega),
    (hunf k n n le_rfl hn).1 _ (measurable_parsevalIntegrand ho _ w ρ φ.continuous hw hρ) (InvQ_ff_of_InvQ ho hm hk _ w ρ (by omega) iq)]
  refine lintegral_congr fun g => ?_
  have e : ∀ ξ : NonzeroVector k n, ff φ w ρ (rat (up le_rfl (rep ξ.1)) * g) = ‖φ g‖ₑ ^ 2 * (w (ra ξ.1 ᵥ* g.val) * ρ (lnd g)) := fun ξ => by
    unfold ff
    rw [hk.reductionTheoryField1.1, hφ.1 _ g (hk.z0 _).2.2.2.2.1, hm.lrow, lastRow_rational_eq hk, (hrep k n n le_rfl hn).1 ξ.1 ξ.2, ho.lnd.2.1, ho.lnd.2.2, zero_add]
  simp only [e]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.St_rep → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_unf → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero → AdelicParsevalIdentity → ColumnAveragingUnderIntegral → CuspidalWhittakerSquareUnfolding := by
  intro hψ hav hmat hrep hom hunf h1 h2 h3 hP hE k _ _ _ n φ w ρ hn hφ hw hρ
  have chain : ∀ j, j < n → ∫⁻ g, ff (co 1 0 φ) w ρ g ∂qm k n 0 = ∫⁻ g, ff (co 1 j φ) w ρ g ∂qm k n j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have := step hψ hav hmat hrep hom hunf h1 h2 h3 hP hE φ w ρ hφ hw hρ (j + 1) (by omega) hj
      rw [Nat.add_sub_cancel] at this
      exact (ih (by omega)).trans this
  rw [← top hmat hrep hom hunf h1 φ w ρ hn hφ hw hρ, ← chain (n - 1) (by omega)]
  exact lintegral_congr fun g => mul_assoc _ _ _

end GeneralLinearForms.Proofs₂.MirabolicParsevalIdentity
