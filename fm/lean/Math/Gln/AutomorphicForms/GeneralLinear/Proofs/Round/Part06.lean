import Gln.AutomorphicForms.GeneralLinear.Group01.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RoundPart2
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

variable {k : Type} [Field k] [NumberField k]

theorem pv_ne (a : (Ad k)ˣ) (v : Pl k) : pv v a.val ≠ 0 := by
  intro h
  have : pv v a.val * pv v (a⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this
theorem mul_ev (B : AdeleComponentProperties k) (v : Pl k) (a : Ad k) (x : v.adicCompletion k) : a * ev v x = ev v (pv v a * x) := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_mul, (B.ev v _).1, (B.ev v _).1, mul_zero]
  · by_cases h : w = v
    · subst h; rw [map_mul, (B.ev w _).2.1, (B.ev w _).2.1]
    · rw [map_mul, (B.ev v _).2.2 w h, (B.ev v _).2.2 w h, mul_zero]

theorem psi_ev (B : AdeleComponentProperties k) {D : (Ad k)ˣ} (hD : IsDif D) (v : Pl k) (z : v.adicCompletion k) (hz : ‖z‖ ≤ ‖pv v D.val‖) :
    psi (ev v z) = 1 := by
  have h0 := pv_ne D v
  have h1 : ‖(pv v D.val)⁻¹ * z‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 h0), mul_one]; exact hz
  have h2 := (hD.2.2 v _).2 h1 1 (by rw [norm_one])
  rwa [mul_ev B, mul_one, mul_inv_cancel_left₀ h0] at h2

end GeneralLinearForms.Proofs₂.RoundPart2
