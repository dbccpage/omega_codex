import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.DeterminantSlices.PositiveVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantSlices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def DetCharacterTwist₂ (u : ℝ) (F : G k n → ℂ) (g : G k n) : ℂ := F g * exp (u * lnd g * I)

theorem norm_HH_eq_norm (u : ℝ) (F : G k n → ℂ) (g : G k n) : ‖DetCharacterTwist₂ u F g‖ = ‖F g‖ := by
  rw [DetCharacterTwist₂, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one]

theorem measurable_detCharacterTwist (ho : OmApi k n) (u : ℝ) (F : G k n → ℂ) (hF : Measurable F) : Measurable (DetCharacterTwist₂ u F) :=
  hF.mul (measurable_exp.comp ((measurable_const.mul (measurable_ofReal.comp (measurable_logNormDet₂ ho))).mul_const _))

theorem HH_rat_mul_of_InvQ (ho : OmApi k n) (hm : MatApi k n) (u : ℝ) (F : G k n → ℂ) (hi : IsInvariantRationalUnipotentFromRow n F) (γ : GL (Fin n) k) (g : G k n) :
    DetCharacterTwist₂ u F (rat γ * g) = DetCharacterTwist₂ u F g := by
  rw [DetCharacterTwist₂, DetCharacterTwist₂, hi γ g (hm.z0 γ).2.2.2.2.1, ho.lnd.2.1, ho.lnd.2.2, zero_add]

theorem HH_zz_mul_of_central_equivariance (hl : IdeleLogNormProperties k) (ho : OmApi k n) (hm : MatApi (Ad k) n) (hn : 0 < n) (u : ℝ) (F : G k n → ℂ)
    (hz : ∀ x g, F (blockScalarDiagonal n (zr k x) * g) = exp (-(n * u * x) * I) * F g) (t : ℝ) (g : G k n) :
    DetCharacterTwist₂ u F (centralRealScalar k n t * g) = DetCharacterTwist₂ u F g := by
  rw [DetCharacterTwist₂, DetCharacterTwist₂, ho.lnd.2.1, lnd_zz_eq_self hl hm hn, centralRealScalar, hz, mul_right_comm, ← exp_add, mul_comm]
  congr 2
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  ring

variable [AdeleTopologyProperties k]

theorem per_eq (u : ℝ) (F : G k n → ℂ) : per u F = ∫ g in lnd ⁻¹' Set.Icc (0 : ℝ) 1, DetCharacterTwist₂ u F g ∂qm k n n := rfl

theorem per_right (hl : IdeleLogNormProperties k) (ho : OmApi k n) (hm : MatApi (Ad k) n) (hm' : MatApi k n) (tr : St_trans) (hr : St_right)
    (hn : 0 < n) (u : ℝ) (F : G k n → ℂ) (hF : Measurable F) (hi : IsInvariantRationalUnipotentFromRow n F)
    (hz : ∀ x g, F (blockScalarDiagonal n (zr k x) * g) = exp (-(n * u * x) * I) * F g) (y : G k n) :
    per u (fun g : G k n => F (g * y)) = exp (-(u * lnd y) * I) * per u F := by
  have hS : MeasurableSet (lnd ⁻¹' Set.Icc (0 : ℝ) 1 : Set (G k n)) := measurable_logNormDet₂ ho measurableSet_Icc
  set Φ : G k n → ℂ := (lnd ⁻¹' Set.Icc (0 : ℝ) 1).indicator (DetCharacterTwist₂ u F) with hΦ
  have mΦ : Measurable Φ := (measurable_detCharacterTwist ho u F hF).indicator hS
  set y' : G k n := y * centralRealScalar k n (-lnd y) with hy'
  have ly : ∀ g : G k n, lnd (g * y') = lnd g := fun g => by
    rw [hy', ho.lnd.2.1, ho.lnd.2.1, lnd_zz_eq_self hl hm hn]; ring
  have mR : Measurable fun g : G k n => g * y' := (continuous_mul_const y').measurable
  have h1 := (tr (G k n) (G k n) (qm k n n) (qm k n n) (fun g => Φ (g * y')) Φ 1 one_pos (mΦ.comp mR) mΦ (fun h hh _ => by
    rw [ENNReal.ofReal_one, one_mul]
    exact (hr k n n (fun g => h (Φ g)) (hh.comp mΦ) (fun γ g _ => by
      simp only [hΦ, Set.indicator_apply, Set.mem_preimage, ho.lnd.2.1, ho.lnd.2.2, zero_add, HH_rat_mul_of_InvQ ho hm' u F hi])).1 y')).2
  rw [per_eq, per_eq, ← integral_indicator hS, ← integral_indicator hS, ← hΦ, ← one_mul (∫ g, Φ g ∂qm k n n)]
  rw [show ((1 : ℂ)) = ((1 : ℝ) : ℂ) by simp, ← h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [hΦ, Set.indicator_apply, Set.mem_preimage, ly]
  split_ifs
  · rw [hy', ← mul_assoc, centralRealScalar, ← GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃, ← centralRealScalar, HH_zz_mul_of_central_equivariance hl ho hm hn u F hz, DetCharacterTwist₂, DetCharacterTwist₂, ho.lnd.2.1,
      mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  · simp

end GeneralLinearForms.Proofs₂.DeterminantSlices
