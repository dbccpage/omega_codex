import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] {n : ℕ}

theorem per_mul_const (u : ℝ) (F : G k n → ℂ) (c : ℂ) : per u (fun x => F x * c) = per u F * c := by
  unfold per
  simp_rw [mul_right_comm _ c]
  exact integral_mul_const _ _

theorem asaiIntegrand_sl (hM : St_mat) (hsl : St_sl) (hO : ReductionTheoryDef3) (hn : 0 < n) (X : Ext k k') (hE : ExtensionEmbeddingProperties X (le_refl n))
    (φ : AdelicBoundedContinuous k' n) (χ : (Ad k)ˣ →* ℂ) (u : ℝ) (hφ : IsInvariantRationalUnipotentFromRow n φ) (hχ : IsChar χ)
    (hz : ∀ y g, φ (blockScalarDiagonal n (X.ιu (zr k y)) * g) * χ (zr k y ^ n) = exp (-(n * u * y) * I) * φ g) :
    (∀ B, IntegrableOn (fun x => AsaiIntegrand X φ χ B x * exp (u * lnd x * I)) {g | lnd g ∈ Set.Icc (0 : ℝ) 1} (qm k n n)) ∧
    (∀ B Y, per u (AsaiIntegrand X φ χ (X.j le_rfl Y * B)) =
      (χ (GeneralLinearGroup.det Y))⁻¹ * exp (-(u * lnd Y) * I) * per u (AsaiIntegrand X φ χ B)) ∧
    (∀ {ι : Type} (s : Finset ι) (B : ι → G k' n),
      per u (fun x => ∑ i ∈ s, AsaiIntegrand X φ χ (B i) x) = ∑ i ∈ s, per u (AsaiIntegrand X φ χ (B i))) := by
  obtain ⟨Bc, hB⟩ := hsl k n hn
  have key := fun B => let P := FB_InvQ_norm_le_and_central_equivariance hM X hE φ χ u hφ hχ hz B
    hB u ‖φ‖ (AsaiIntegrand X φ χ B) P.1.measurable P.2.1 P.2.2.1 P.2.2.2
  have hl := (hO k n).lnd
  have hint : ∀ B, IntegrableOn (fun x => AsaiIntegrand X φ χ B x * exp (u * lnd x * I)) {g | lnd g ∈ Set.Icc (0 : ℝ) 1} (qm k n n) := by
    intro B
    refine Integrable.mul_bdd (c := 1) (key B).2.1 ?_ (ae_of_all _ fun x => ?_)
    · exact (Continuous.cexp ((continuous_const.mul (continuous_ofReal.comp hl.1)).mul continuous_const)).aestronglyMeasurable
    · rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  refine ⟨hint, ?_, ?_⟩
  · intro B Y
    have h1 := (key B).2.2.1 Y
    have h2 : (fun g => AsaiIntegrand X φ χ B (g * Y)) = fun x => AsaiIntegrand X φ χ (X.j le_rfl Y * B) x * χ (GeneralLinearGroup.det Y) := by
      funext x; simp only [AsaiIntegrand, map_mul]; rw [mul_assoc (X.j le_rfl x)]; ring
    rw [h2, per_mul_const] at h1
    have hne : χ (GeneralLinearGroup.det Y) ≠ 0 := by
      intro h0; have := hχ.abs (GeneralLinearGroup.det Y); rw [h0, norm_zero] at this; exact zero_ne_one this
    rw [mul_assoc, ← h1, mul_comm (per u _) _, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · intro ι s B
    unfold per
    simp_rw [Finset.sum_mul]
    exact integral_finset_sum _ fun i _ => hint (B i)
end

end GeneralLinearForms.Proofs₂.AsaiPeriod
