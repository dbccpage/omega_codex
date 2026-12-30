import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

theorem uniq (c c' : ℕ → ℂ) (b : Multiset ℂ) (h : IsInverseEulerSeries c b) (h' : IsInverseEulerSeries c' b) : c = c' := by
  unfold IsInverseEulerSeries at h h'
  have e : PowerSeries.mk c = PowerSeries.mk c' := by
    calc PowerSeries.mk c = PowerSeries.mk c * (PowerSeries.mk c' * (b.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod) := by rw [h', mul_one]
      _ = (PowerSeries.mk c * (b.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod) * PowerSeries.mk c' := by ring
      _ = PowerSeries.mk c' := by rw [h, one_mul]
  funext k
  have := congrArg (PowerSeries.coeff k) e
  simpa using this

theorem rescale_one_sub_C_mul_X (w z : ℂ) : PowerSeries.rescale w (1 - PowerSeries.C z * PowerSeries.X) = 1 - PowerSeries.C (w * z) * PowerSeries.X := by
  have hC : PowerSeries.rescale w (PowerSeries.C z) = PowerSeries.C z := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · simp [h]
    · simp
  rw [map_sub, map_one, map_mul, hC, PowerSeries.rescale_X, map_mul]
  ring

theorem series_rescale (c : ℕ → ℂ) (b : Multiset ℂ) (w : ℂ) (h : IsInverseEulerSeries c b) : IsInverseEulerSeries (fun k => w ^ k * c k) (b.map fun z => w * z) := by
  unfold IsInverseEulerSeries at h ⊢
  have := congrArg (PowerSeries.rescale w) h
  rw [map_mul, map_one, map_multiset_prod, Multiset.map_map] at this
  rw [Multiset.map_map]
  have e1 : PowerSeries.rescale w (PowerSeries.mk c) = PowerSeries.mk (fun k => w ^ k * c k) := by
    ext n; simp [PowerSeries.coeff_rescale]
  rw [e1] at this
  have e2 : ((fun z => 1 - PowerSeries.C z * PowerSeries.X) ∘ fun z => w * z) = (⇑(PowerSeries.rescale w) ∘ fun z : ℂ => 1 - PowerSeries.C z * PowerSeries.X) := by
    funext z
    simp only [Function.comp, rescale_one_sub_C_mul_X]
  rw [e2]; exact this

theorem dn_succ (n p k : ℕ) (hp : p.Prime) : dn (n + 1) (p ^ (k + 1)) = dn n (p ^ (k + 1)) + dn (n + 1) (p ^ k) := by
  have h : ∀ k, dn (n + 1) (p ^ k) = ∑ i ∈ Finset.range (k + 1), dn n (p ^ i) := by
    intro k
    unfold dn
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rw [h (k + 1), h k, Finset.sum_range_succ, add_comm]

theorem dn_zero (n p : ℕ) : dn n (p ^ 0) = 1 := by
  unfold dn
  rw [pow_zero]
  have hM : (ArithmeticFunction.zeta ^ n).IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
  exact hM.map_one

theorem bound (p : ℕ) (Q : ℝ) (hp : p.Prime) (hQ : 0 ≤ Q) (b : Multiset ℂ) :
    ∀ (c : ℕ → ℂ), IsInverseEulerSeries c b → (∀ z ∈ b, ‖z‖ ≤ Q) → ∀ k, ‖c k‖ ≤ dn b.card (p ^ k) * Q ^ k := by
  induction b using Multiset.induction_on with
  | empty =>
    intro c h _ k
    unfold IsInverseEulerSeries at h
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at h
    have hk := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one] at hk
    rw [hk]
    split_ifs with h0
    · subst h0
      rw [dn_zero]; simp
    · rw [norm_zero]; positivity
  | cons z b ih =>
    intro c h hz k
    unfold IsInverseEulerSeries at h
    rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc] at h
    set c' : ℕ → ℂ := fun k => PowerSeries.coeff k (PowerSeries.mk c * (1 - PowerSeries.C z * PowerSeries.X)) with hc'
    have hm : PowerSeries.mk c' = PowerSeries.mk c * (1 - PowerSeries.C z * PowerSeries.X) := by
      ext n; simp [hc']
    have hS : IsInverseEulerSeries c' b := by unfold IsInverseEulerSeries; rw [hm]; exact h
    have hb := ih c' hS (fun y hy => hz y (Multiset.mem_cons_of_mem hy))
    have hzQ := hz z (Multiset.mem_cons_self z b)
    have e0 : c 0 = c' 0 := by
      simp [hc', mul_sub, ← mul_assoc]
    have e1 : ∀ k, c (k + 1) = c' (k + 1) + z * c k := by
      intro k
      simp only [hc', mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, ← mul_assoc, PowerSeries.coeff_succ_mul_X]
      rw [mul_comm (PowerSeries.mk c), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      ring
    rw [Multiset.card_cons]
    induction k with
    | zero =>
      have := hb 0
      rw [dn_zero] at this ⊢
      rw [e0]; exact this
    | succ k ihk =>
      rw [e1, dn_succ _ _ _ hp]
      push_cast
      calc ‖c' (k + 1) + z * c k‖ ≤ ‖c' (k + 1)‖ + ‖z‖ * ‖c k‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ dn b.card (p ^ (k + 1)) * Q ^ (k + 1) + Q * (dn (b.card + 1) (p ^ k) * Q ^ k) := by
            gcongr
            exact hb (k + 1)
        _ = _ := by ring

theorem main : HeckeSeriesCoefficientBound := by
  refine ⟨uniq, series_rescale, ?_, ?_⟩
  · intro p k Q c b hp hQ h hz
    exact bound p Q hp hQ b c h hz k
  · intro n
    have hM : (ArithmeticFunction.zeta ^ n).IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
    exact ⟨hM.map_one, fun m m' h => hM.map_mul_of_coprime h⟩

end GeneralLinearForms.Proofs₂.HeckeSeriesBound
