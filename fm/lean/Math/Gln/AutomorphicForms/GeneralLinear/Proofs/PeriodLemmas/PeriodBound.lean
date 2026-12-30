import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.HeckeOrbits
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

section mat
variable {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ}
theorem tinv_apply_eq_inv_apply_swap (g : GL (Fin n) R) (a b : Fin n) :
    ((transposeInverse₃ g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) b a := rfl
theorem map_tinv' (f : R →+* R') (g : GL (Fin n) R) :
    GeneralLinearGroup.map f (transposeInverse₃ g) = transposeInverse₃ (GeneralLinearGroup.map f g) := by
  ext a b
  rw [GeneralLinearGroup.map_apply, tinv_apply_eq_inv_apply_swap, tinv_apply_eq_inv_apply_swap, ← GeneralLinearGroup.map_inv, GeneralLinearGroup.map_apply]
end mat

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

structure IsGoodIntegrand (F : G k n → ℂ) : Prop where
  cont : Continuous F
  q : IsInvariantRationalUnipotentFromRow n F
  bd : ∃ C, ∀ g, ‖F g‖ ≤ C
  z : ∀ x g, F (blockScalarDiagonal n (RankinSelbergDefinitions.zr k x) * g) = F g

theorem Gf_const_fun (c : ℂ) : IsGoodIntegrand (fun _ : G k n => c) :=
  ⟨continuous_const, fun _ _ _ => rfl, ⟨‖c‖, fun _ => le_rfl⟩, fun _ _ => rfl⟩

abbrev S0 : Set (G k n) := {g | lnd g ∈ Set.Icc (0 : ℝ) 1}

theorem period_zero_eq_setIntegral (F : G k n → ℂ) : per 0 F = ∫ g in S0, F g ∂qm k n n := by
  simp only [per, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

theorem sl_good (hsl : ReductionTheory.St_sl) (hn : 0 < n) : ∃ B : ℝ, ∀ F : G k n → ℂ, IsGoodIntegrand F → ∀ C, (∀ g, ‖F g‖ ≤ C) →
    ‖per 0 F‖ ≤ B * C ∧ IntegrableOn F S0 (qm k n n) ∧ (∀ y, per 0 (fun g => F (g * y)) = per 0 F) ∧
    (F ≠ 0 → 0 < (per 0 fun g => F g * conj (F g)).re) := by
  obtain ⟨B, hB⟩ := hsl k n hn
  refine ⟨B, fun F hF C hC => ?_⟩
  obtain ⟨h1, h2, h3, -, h5⟩ := hB 0 C F hF.cont.measurable hF.q hC (fun x g => by rw [hF.z]; simp)
  exact ⟨h1, h2, fun y => by rw [h3 y]; simp, h5 hF.cont⟩

end GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound
