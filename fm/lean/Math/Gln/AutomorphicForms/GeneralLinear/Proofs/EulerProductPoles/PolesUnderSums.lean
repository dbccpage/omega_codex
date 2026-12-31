import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.L_b17
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

section
variable {k : Type} [Field k] [NumberField k]

theorem one_lt_primePowerNorm_of_two_le (hq : ∀ v : Pl k, 2 ≤ q v) (p : PlaceExponentPair k) : 1 < Qp p := by
  unfold Qp; exact one_lt_pow₀ (by linarith [hq p.1]) (PNat.ne_zero p.2)

theorem lw_congr_of_eq_outside (S : Finset (Pl k)) (f g : PlaceExponentPair k → ℂ) (h : ∀ p : PlaceExponentPair k, p.1 ∉ S → f p = g p) :
    lw S f = lw S g := by
  funext p; unfold lw
  by_cases hp : p.1 ∈ S
  · simp [hp]
  · simp [hp, h p hp]

theorem pole_congr_off {I : Set ℝ} {S : Finset (Pl k)} {f g : PlaceExponentPair k → ℂ} {c : ℂ}
    (h : ∀ p : PlaceExponentPair k, p.1 ∉ S → f p = g p) (hf : HasSimplePoleOnLogDerivSeries I S f c) : HasSimplePoleOnLogDerivSeries I S g c := by
  unfold HasSimplePoleOnLogDerivSeries at *; rw [← lw_congr_of_eq_outside S f g h]; exact hf

theorem pole_sum₂ (hP : DirichletSeriesPoleRules (Qp (k := k))) {ι : Type} (m : Multiset ι) {I : Set ℝ} {S : Finset (Pl k)}
    (f : ι → PlaceExponentPair k → ℂ) (c : ι → ℂ) (h : ∀ i ∈ m, HasSimplePoleOnLogDerivSeries I S (f i) (c i)) :
    HasSimplePoleOnLogDerivSeries I S (fun p => (m.map fun i => f i p).sum) (m.map c).sum := by
  unfold HasSimplePoleOnLogDerivSeries at *
  have e : lw S (fun p => (m.map fun i => f i p).sum) = fun p => (m.map fun i => lw S (f i) p).sum := by
    funext p; unfold lw
    by_cases hp : p.1 ∈ S
    · simp [hp]
    · simp [hp, Multiset.sum_map_mul_right]
  rw [e]; exact hP.sum ι m I _ c h

theorem almostEverywhereEq_of_eqOff {S : Finset (Pl k)} {a b : Sys k} (h : EqOff S a b) : EqAlmostEverywhere a b := by
  unfold EqAlmostEverywhere; rw [Filter.eventually_cofinite]
  refine (S.finite_toSet).subset ?_
  intro v hv; by_contra h'; exact hv (h v h')

theorem ps_tw (a : Sys k) (c : Pl k → ℂ) (p : PlaceExponentPair k) :
    ps 1 (tw a c) p = c p.1 ^ (1 * (p.2 : ℕ)) * ps 1 a p := by
  unfold ps tw
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1; apply Multiset.map_congr rfl; intro z _; simp [mul_pow, mul_comm]

end

end GeneralLinearForms.Proofs₂.L_b17
