import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.ExceptionalPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem diagonalGL_one₄ {R : Type} [CommRing R] {n : ℕ} : (dg (1 : Fin n → Rˣ) : GL (Fin n) R) = 1 := by
  apply Units.ext
  simp [dg]

variable {k : Type} [Field k] [NumberField k] {k' : Type} [Field k'] [NumberField k'] [Algebra k k'] {n : ℕ}

theorem norm_localPart_le_of_integral_mul_inv_mul {M M₁ M₂ : (Ad k)ˣ} (h : IsIntegralAdele₂ (M * (M₁ * M₂)⁻¹).val) (h1 : IsIntegralAdele₂ M₁.val) (v : Pl k) :
    ‖pv v M.val‖ ≤ ‖pv v M₂.val‖ := by
  have e : M.val = (M * (M₁ * M₂)⁻¹).val * M₁.val * M₂.val := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  rw [e, map_mul, map_mul, norm_mul, norm_mul]
  calc _ ≤ 1 * 1 * ‖pv v M₂.val‖ := by
        gcongr
        · exact h v
        · exact h1 v
    _ = _ := by ring

theorem prepared_mul_modulus_extension [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {X : Dat k k'} (hE : ExtensionEmbeddingProperties X.toExt (le_refl n)) {η : (Ad k')ˣ →* ℂ} {S : Finset (Pl k)} {A : Sys k'}
    {M M₂ : (Ad k)ˣ} {φ : AdelicBoundedContinuous k' n} (h : IsPreparedCuspForm X η S A M φ) (h2 : IsModulus₂ S M₂) : IsPreparedCuspForm X η S A (M * M₂) φ := by
  refine ⟨h.ch, h.mem, h.sm, modulus_mul₁₁ h.md h2, fun y g hy => h.lev y g ⟨hy.1, hy.2.1, fun w => ⟨(hy.2.2 w).1, fun a b => ?_⟩⟩⟩
  refine ((hy.2.2 w).2 a b).trans ?_
  have : (X.ιu (M * M₂)).val = (X.ιu M).val * X.ι M₂.val := by simp [Ext.ιu]
  rw [this, map_mul, norm_mul]
  calc _ ≤ ‖pv w (X.ιu M).val‖ * 1 := by
        gcongr
        exact (hE.itg _).2 h2.2.1 w
    _ = _ := mul_one _

theorem split_of_two {v : Pl k} (h : Split k' v ∨ Inert k' v) {w w' : Pl k'} (hw : w.under (𝓞 k) = v) (hw' : w'.under (𝓞 k) = v)
    (hne : w ≠ w') : Split k' v := by
  rcases h with h | ⟨w₀, h0, -⟩
  · exact h
  · exact absurd (((h0 w).1 hw).trans ((h0 w').1 hw').symm) hne

end GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
