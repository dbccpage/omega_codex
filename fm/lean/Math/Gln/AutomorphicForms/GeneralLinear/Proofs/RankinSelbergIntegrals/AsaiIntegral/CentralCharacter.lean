import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.CharacterNearOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {k' : Type} [Field k'] [NumberField k'] [Algebra k k'] {n : ℕ}

def chB (n : ℕ) (χ : (Ad k)ˣ →* ℂ) (h : IsChar χ) : AdelicBoundedContinuous k n :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun g => χ (GeneralLinearGroup.det g)) (h.cont.comp cont_det) 1
    (fun g => by rw [h.abs])

def LL (X : Ext k k') (hj : Continuous (X.j (le_refl n))) (b : AdelicBoundedContinuous k n) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n) : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k n :=
  (ContinuousLinearMap.mul ℂ (AdelicBoundedContinuous k n) b).comp ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨X.j (le_refl n), hj⟩).comp T)

theorem twistedRestrictionOperator_apply (X : Ext k k') (hj : Continuous (X.j (le_refl n))) (χ : (Ad k)ˣ →* ℂ) (h : IsChar χ) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n)
    (φ : AdelicBoundedContinuous k' n) (g : G k n) : LL X hj (chB n χ h) T φ g = T φ (X.j le_rfl g) * χ (GeneralLinearGroup.det g) := by
  simp only [LL, chB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', BoundedContinuousFunction.mul_apply]
  rw [mul_comm]; rfl

theorem norm_LL_chB_le_one (X : Ext k k') (hj : Continuous (X.j (le_refl n))) (χ : (Ad k)ˣ →* ℂ) (h : IsChar χ) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n)
    (hT : ‖T‖ ≤ 1) : ‖LL X hj (chB n χ h) T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro g
  rw [twistedRestrictionOperator_apply, norm_mul, h.abs, mul_one]
  calc ‖T φ (X.j le_rfl g)‖ ≤ ‖T φ‖ := (T φ).norm_coe_le_norm _
    _ ≤ ‖T‖ * ‖φ‖ := T.le_opNorm φ
    _ ≤ 1 * ‖φ‖ := by gcongr
    _ = ‖φ‖ := one_mul _

theorem chi_rat {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) (γ : GL (Fin n) k) : χ (GeneralLinearGroup.det (rat γ : G k n)) = 1 := by
  unfold rat
  rw [GeneralLinearGroup.map_det]
  exact h.triv _

theorem rationalInvariant_comp_mul_char_det (hm : MatApi k' n) {X : Ext k k'} (hE : ExtensionEmbeddingProperties X (le_refl n)) {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) {ψ : G k' n → ℂ}
    (hψ : IsInvariantRationalUnipotentFromRow n ψ) : IsInvariantRationalUnipotentFromRow n fun g : G k n => ψ (X.j le_rfl g) * χ (GeneralLinearGroup.det g) := by
  intro γ g _
  show ψ (X.j le_rfl (rat γ * g)) * χ (GeneralLinearGroup.det (rat γ * g)) = _
  rw [map_mul, map_mul, map_mul, chi_rat h, one_mul, hE.rat, hψ _ _ (hm.z0 _).2.2.2.2.1]

theorem extensionEmbedding_scalar (hm : MatApi (Ad k) n) (hm' : MatApi (Ad k') n) (X : Ext k k') (z : (Ad k)ˣ) :
    X.j (le_refl n) (blockScalarDiagonal n z) = blockScalarDiagonal n (X.ιu z) := by
  show up le_rfl (GeneralLinearGroup.map X.ι (blockScalarDiagonal n z)) = _
  rw [hm'.reductionTheoryField1.1, hm.dg.2.2.1, hm'.dg.2.2.1, (hm.map (Ad k') X.ι).2.2.1]
  congr 1
  ext j
  simp [Ext.ιu]

theorem det_scalarGL (hm : MatApi (Ad k) n) (z : (Ad k)ˣ) : GeneralLinearGroup.det (blockScalarDiagonal n z : G k n) = z ^ n := by
  rw [hm.dg.2.2.1, hm.dg.2.1]
  simp

theorem cen_L (hm : MatApi (Ad k) n) (hm' : MatApi (Ad k') n) (X : Ext k k') {χ : (Ad k)ˣ →* ℂ} {η : (Ad k')ˣ →* ℂ} {ψ : G k' n → ℂ}
    (hψ : ∀ z g, ψ (blockScalarDiagonal n z * g) = η z * ψ g) (z : (Ad k)ˣ) (g : G k n) :
    ψ (X.j le_rfl (blockScalarDiagonal n z * g)) * χ (GeneralLinearGroup.det (blockScalarDiagonal n z * g)) =
      η (X.ιu z) * χ (z ^ n) * (ψ (X.j le_rfl g) * χ (GeneralLinearGroup.det g)) := by
  rw [map_mul, map_mul, map_mul, extensionEmbedding_scalar hm hm', hψ, det_scalarGL hm]; ring

theorem cen_eq (hn : 0 < n) {a b c : ℂ} {u₁ u₀ y : ℝ} (ha : a = exp (-(u₁ * y) * I)) (hb : b = exp (-(u₀ * y) * I)) (hc : c = 1) :
    a * (b * c) ^ n = exp (-(n * ((u₁ / n + u₀ : ℝ) : ℂ) * y) * I) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ha, hb, hc, mul_one, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

end GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
