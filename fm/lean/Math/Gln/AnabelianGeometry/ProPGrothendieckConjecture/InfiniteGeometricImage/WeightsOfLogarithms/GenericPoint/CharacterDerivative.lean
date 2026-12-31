import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.FormsOnLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Main

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology PowerSeries ProPGrothendieck.VirtuallySolubleAction
open scoped MvPowerSeries.WithPiTopology Classical
theorem trace_bracket_connection {R H : Type} [CommRing R] [AddCommGroup H] [Module R H] [Module.Free R H] [Module.Finite R H] (δ : R →+ R) (N : H →+ H) (hN : ∀ f c, N (f • c) = δ f • c + f • N c) (T T' : Module.End R H)
    (h : ∀ c, T' c = N (T c) - T (N c)) : LinearMap.trace R H T' = δ (LinearMap.trace R H T) := by
  let b := Module.Free.chooseBasis R H
  have n : ∀ c i, b.repr (N c) i = δ (b.repr c i) + ∑ j, b.repr c j * b.repr (N (b j)) i := fun c i => by
    conv_lhs => rw [← b.sum_repr c]
    simp only [map_sum, hN, map_add, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, b.repr_self_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have t : ∀ c i, b.repr (T c) i = ∑ j, b.repr c j * b.repr (T (b j)) i := fun c i => by
    conv_lhs => rw [← b.sum_repr c]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp only [LinearMap.trace_eq_matrix_trace R b, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, h, map_sub, Finsupp.sub_apply, n (T _), t (N _), map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [add_sub_assoc, Finset.sum_comm, sub_eq_zero.2 (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _), add_zero]
theorem cocycle_symm_of_vanish_on_commutator {V R : Type} [Group V] [CommRing R] (Ψ : V →* R) {c : V → R} (h : ∀ u v, c (u * v) = c u + Ψ u * c v) (z : ∀ y ∈ commutator V, c y = 0) (u y : V) : c y * (Ψ u - 1) = c u * (Ψ y - 1) := by
  have a := h (y * u * y⁻¹ * u⁻¹) (u * y)
  have e : Ψ (y * u * y⁻¹ * u⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, mul_right_comm (Ψ y), ← map_mul, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  have z' : c (y * u * y⁻¹ * u⁻¹) = 0 := z _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top u))
  rw [z', e, show y * u * y⁻¹ * u⁻¹ * (u * y) = y * u by group, h, h] at a
  linear_combination -a
variable {p : ℕ} [Fact p.Prime]
def eulerOperator : ℂ_[p]⟦X⟧ →+ ℂ_[p]⟦X⟧ := (AddMonoidHom.mulLeft X).comp (derivative (R := ℂ_[p])).toLinearMap.toAddMonoidHom
theorem coeff_eulerOperator (f : ℂ_[p]⟦X⟧) (n : ℕ) : coeff n (eulerOperator f) = n * coeff n f := by
  show coeff n (X * derivative (R := ℂ_[p]) f) = _
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
theorem eulerOperator_mul (f g : ℂ_[p]⟦X⟧) : eulerOperator (f * g) = eulerOperator f * g + f * eulerOperator g := by
  show X * derivative (R := ℂ_[p]) (f * g) = X * derivative (R := ℂ_[p]) f * g + f * (X * derivative (R := ℂ_[p]) g)
  rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
theorem eq_zero_of_iterate_derivation_add_id {f : ℂ_[p]⟦X⟧} (m : ℕ) (h : (fun g => eulerOperator g + g)^[m] f = 0) : f = 0 := by
  induction m with
  | zero => exact h
  | succ m i =>
    rw [Function.iterate_succ_apply'] at h
    exact i (PowerSeries.ext fun n => by
      have := congrArg (coeff n) h
      rw [map_add, coeff_eulerOperator, map_zero, ← add_one_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast n.succ_ne_zero) |>.trans (map_zero _).symm)
theorem waD_of_character_powers {ζ : ℂ_[p]} {N : ℕ} (o : ζ ^ p ^ N = 1) (l : ℂ_[p]) (τ : ℕ → ℂ_[p]⟦X⟧) (h : ∀ n, τ n = ζ ^ p ^ n • rescale ((p : ℂ_[p]) ^ n * l) (exp ℂ_[p])) : hasPrimePowerDerivative p τ 1 (l • X) := powerSeries_tendsto_of_tendsto_coeff fun d => by
  have e : ∀ n ≥ N, coeff d (((p : ℂ_[p]) ^ n)⁻¹ • (τ n - 1)) = ((p : ℂ_[p]) ^ n)⁻¹ * (((p : ℂ_[p]) ^ n * l) ^ d / d.factorial - if d = 0 then 1 else 0) := fun n g => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le g
    rw [h, pow_add p, pow_mul, o, one_pow, map_smul, map_sub, coeff_smul_rescale_exp, coeff_one, one_mul, smul_eq_mul]
  refine Tendsto.congr' ((eventually_ge_atTop N).mono fun n g => (e n g).symm) ?_
  have p0 : ∀ n, (p : ℂ_[p]) ^ n ≠ 0 := fun n => pow_ne_zero n prime_cast_padicComplex_ne_zero₂
  rcases d with _ | _ | d
  · simp
  · have : coeff (0 + 1) (l • (X : ℂ_[p]⟦X⟧)) = l := by simp
    rw [this]
    exact tendsto_const_nhds.congr fun n => by rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, if_neg one_ne_zero, sub_zero, inv_mul_cancel_left₀ (p0 n)]
  · have : coeff (d + 2) (l • (X : ℂ_[p]⟦X⟧)) = 0 := by rw [map_smul, coeff_X, if_neg (by omega), smul_zero]
    rw [this]
    have t := ((tendsto_prime_pow_padicComplex_zero (p := p)).pow (d + 1)).mul_const (l ^ (d + 2) / ((d + 2).factorial : ℂ_[p]))
    rw [zero_pow (Nat.succ_ne_zero d), zero_mul] at t
    exact t.congr fun n => by
      rw [if_neg (by omega), sub_zero, mul_pow, pow_succ ((p : ℂ_[p]) ^ n) (d + 1)]
      field_simp [p0 n]
end ProPGrothendieck.SO.F
