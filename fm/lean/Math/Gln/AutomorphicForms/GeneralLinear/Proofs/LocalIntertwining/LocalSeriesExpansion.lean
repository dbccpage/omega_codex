import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.LaurentCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CoefficientLowerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.LaurentPolynomials
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.SatakeParameters.RootMultiplicity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.Shift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {k : Type} [Field k] [NumberField k]

def Gd (u : Pl k) {n : ℕ} (c : k) (t : u.adicCompletion k) (w : GL (Fin n) (u.adicCompletion k) → ℂ) : Prop := IsLocalWhittakerType u c w ∧ Mgl u w ∧ IsCongruenceRightInvariant u t w

theorem series (hLsf : St_Lsf) (hwsU : UniformWhittakerSupportBound) [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (c : k) (ϖ : (u.adicCompletion k)ˣ) (t : u.adicCompletion k) (hc0 : c ≠ 0) (hm : 0 < m) (hϖ : Unif u ϖ) (ht : t ≠ 0)
    (W : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (W' : GL (Fin m) (u.adicCompletion k) → ℂ) (h : Gd u c t W) (h' : Gd u (-c) t W') :
    ∃ (K : ℕ) (ρ : ℝ), 0 < ρ ∧ (∀ j : ℤ, j < -(K : ℤ) → Lc u ϖ (fun h => W (up m.le_succ h) * W' h * 1) j = 0) ∧
      (∀ x : ℂ, ‖x‖ < ρ → Summable fun ν : ℕ => Lc u ϖ (fun h => W (up m.le_succ h) * W' h * 1) ((ν : ℤ) - K) * x ^ ν) ∧
      ∀ x : ℂ, x ≠ 0 → LocalPairPowerSeries u ϖ W W' (fun _ => 1) x = (x ^ K)⁻¹ * ∑' ν : ℕ, Lc u ϖ (fun h => W (up m.le_succ h) * W' h * 1) ((ν : ℤ) - K) * x ^ ν := by
  obtain ⟨K0, hK⟩ := hLsf k u m c ϖ t hc0 hm hϖ ht
  obtain ⟨C, hC⟩ := GeneralLinearForms.Proofs₂.LaurentCoefficientVanishing.lc_van hwsU k u m c ϖ t hc0 hϖ ht
  obtain ⟨ρ, hρ, hx⟩ := hK W W' h.1 h.2.2 h.2.1 h'.1 h'.2.2 h'.2.1
  have hC' := hC W W' h.1 h.2.2
  have hL : ∀ x : ℂ, LocalPairPowerSeries u ϖ W W' (fun _ => 1) x = ∑' j : ℤ, Lc u ϖ (fun h => W (up m.le_succ h) * W' h * 1) j * x ^ j := fun x => rfl
  simp only [hL]
  generalize Lc u ϖ (fun h => W (up m.le_succ h) * W' h * 1) = a at hx hC' ⊢
  have van : ∀ j : ℤ, j < -((K0 + (-C).toNat : ℕ) : ℤ) → a j = 0 := fun j hj => hC' j (by push_cast at hj; omega)
  refine ⟨K0 + (-C).toNat, ρ, hρ, van, fun x hxn => ?_, fun x hx0 => GeneralLinearForms.Proofs₂.LocalSizeInequality.shift a _ van x hx0⟩
  rw [← summable_nat_add_iff (-C).toNat]
  have e : (fun n : ℕ => a (((n + (-C).toNat : ℕ) : ℤ) - ((K0 + (-C).toNat : ℕ) : ℤ)) * x ^ (n + (-C).toNat)) = fun n : ℕ => x ^ (-C).toNat * (a ((n : ℤ) - K0) * x ^ n) := by
    funext n
    rw [show (((n + (-C).toNat : ℕ) : ℤ) - ((K0 + (-C).toNat : ℕ) : ℤ)) = (n : ℤ) - K0 by push_cast; ring, pow_add]; ring
  rw [e]
  exact (hx x hxn).1.mul_left _

end GeneralLinearForms.Proofs₂.LocalIntertwiningSeries
