import Gln.AutomorphicForms.GeneralLinear.Proofs.UniformDecay.BoxScaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformDecayContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.UniformDecay
open GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem inv_vec (hl : IdeleLogNormProperties k) (y : ℝ) (g : G k m) (N₀ : ℕ) (ξ : Fin m → k) :
    (blockScalarDiagonal m (zr k y) * g).inv *ᵥ ra ((N₀ : k) • ξ) = fun i => (zr k (-y)).val * ((N₀ : Ad k) * (g.inv *ᵥ ra ξ) i) := by
  have e2 : ((blockScalarDiagonal m (zr k y))⁻¹ : G k m).val *ᵥ ra ((N₀ : k) • ξ) = ((zr k (-y)).val * N₀) • ra ξ := by
    funext j
    simp [blockScalarDiagonal, mulVec_diagonal, ra, zr_inv_eq_zr_neg hl, mul_assoc]
  rw [Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, e2, mulVec_smul]
  funext i
  simp [mul_assoc]

theorem bd2 (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hmA : MatApi (Ad k) m) (hlm : ∀ g h : G k m, lnd (g * h) = lnd g + lnd h)
    (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (u₀ : ℝ)
    (hL2 : ∀ x y g, L (v x) (blockScalarDiagonal m (zr k y) * g) = exp (-(m * u₀ * y) * I) * L (v x) g)
    (N : ℕ) (C2 : ℝ) (hC2 : ∀ x (g : G k m), (∃ ξ : NonzeroVector k m, ∀ i, (g.inv *ᵥ ra ξ.1) i ∈ box 1) →
      ‖L (v x) g‖ ≤ C2 * Real.exp (((2 * N : ℕ) : ℝ) * lnd g))
    (N₀ : ℕ) (hN : N₀ ≠ 0) (g : G k m) (ξ : Fin m → k) (hξ : ξ ≠ 0) (hz : ∀ i, IsIntegralAdele₂ ((N₀ : Ad k) * (g.inv *ᵥ ra ξ) i)) :
    ‖L (vh v (pinf ∘ (g.inv *ᵥ ra ξ))) g‖ ≤ (volume.real (tsupport v) * max C2 0 * (N₀ : ℝ) ^ (2 * N * m * Module.finrank ℚ k)) *
      Real.exp (N * lnd g) ^ 2 * (1 + ‖pinf ∘ (g.inv *ᵥ ra ξ)‖) ^ (2 * N * m * Module.finrank ℚ k) := by
  set uu := pinf ∘ (g.inv *ᵥ ra ξ) with huu
  set lam : ℝ := N₀ * (1 + ‖uu‖) with hlam
  set y : ℝ := (Module.finrank ℚ k : ℝ) * Real.log lam with hy
  have N1 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN
  have lam0 : 0 < lam := by positivity
  have pt : ∀ x, ‖L (v x) g‖ ≤ max C2 0 * Real.exp (N * lnd g) ^ 2 * lam ^ (2 * N * m * Module.finrank ℚ k) := by
    intro x
    have e0 : ‖L (v x) g‖ = ‖L (v x) (blockScalarDiagonal m (zr k y) * g)‖ := by
      rw [hL2, norm_mul, show -((m : ℂ) * u₀ * y) * I = ((-(m * u₀ * y) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hbx : ∃ ξ' : NonzeroVector k m, ∀ i, ((blockScalarDiagonal m (zr k y) * g).inv *ᵥ ra ξ'.1) i ∈ box 1 :=
      ⟨⟨(N₀ : k) • ξ, smul_ne_zero (Nat.cast_ne_zero.2 hN) hξ⟩, fun i => by
        rw [inv_vec hl]
        exact box_scal hb hl N₀ hN _ (hz i) ‖uu‖ (norm_le_pi_norm uu i)⟩
    have hlnd : lnd (blockScalarDiagonal m (zr k y) * g) = m * y + lnd g := by
      rw [hlm, GeneralLinearForms.Proofs₂.TestFunctionDecay.logNormDet_scalar₃ hl hmA, (hl.zr y).1]
    rw [e0]
    refine (hC2 x _ hbx).trans ?_
    rw [hlnd]
    have hp : lam ^ (2 * N * m * Module.finrank ℚ k) = Real.exp (((2 * N * m * Module.finrank ℚ k : ℕ) : ℝ) * Real.log lam) := by
      rw [Real.exp_nat_mul, Real.exp_log lam0]
    have e1 : Real.exp (((2 * N : ℕ) : ℝ) * (m * y + lnd g)) = Real.exp (N * lnd g) ^ 2 * lam ^ (2 * N * m * Module.finrank ℚ k) := by
      rw [hp, ← Real.exp_nat_mul _ 2, ← Real.exp_add, hy]
      congr 1
      push_cast
      ring
    rw [e1, mul_assoc (max C2 0)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have e := integral_conj_ee_mul_eq_apply_vh v hv hs (evL L g) uu
  simp only [evalComp_apply₂] at e
  have ez : ∀ x, x ∉ tsupport v → conj (ee (x ⬝ᵥ uu)) * L (v x) g = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero]; simp
  rw [← e, ← setIntegral_eq_integral_of_forall_compl_eq_zero ez]
  refine (norm_setIntegral_le_of_norm_le_const (C := max C2 0 * Real.exp (N * lnd g) ^ 2 * lam ^ (2 * N * m * Module.finrank ℚ k))
    hs.isCompact.measure_lt_top (fun x _ => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, RCLike.norm_conj, GeneralLinearForms.Proofs₂.TestFunctionDecay.norm_archAddChar_eq_one, one_mul]
    exact pt x
  · rw [hlam, mul_pow]
    ring

end GeneralLinearForms.Proofs₂.UniformDecayContinuation
