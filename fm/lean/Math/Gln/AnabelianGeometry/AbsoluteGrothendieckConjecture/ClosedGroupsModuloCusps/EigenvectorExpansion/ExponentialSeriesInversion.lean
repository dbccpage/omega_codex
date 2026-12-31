import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.EigenvectorExpansion.HolomorphicLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m k k' : ℕ}

def shiftedEulerConnection (A : Matrix (Fin k) (Fin k) (PS m CC)) (γ : CC) : (Fin k → PS m CC) →+ (Fin k → PS m CC) :=
  AddMonoidHom.mk' (fun x i => WeightedEulerOperator (Fin.cons 1 0) (x i) + (A *ᵥ x) i - C γ * X 0 * x i) fun x y => by
    funext i
    simp only [Pi.add_apply, seriesEuler_add, mulVec_add]
    ring

theorem shiftedEulerConnection_apply (A : Matrix (Fin k) (Fin k) (PS m CC)) (γ : CC) (x : Fin k → PS m CC) (i : Fin k) :
    shiftedEulerConnection A γ x i = WeightedEulerOperator (Fin.cons 1 0) (x i) + (A *ᵥ x) i - C γ * X 0 * x i := rfl

theorem continuous_mulVec_series (L : Matrix (Fin k') (Fin k) (PS m CC)) : Continuous fun x : Fin k → PS m CC => L *ᵥ x :=
  continuous_const.matrix_mulVec continuous_id

theorem continuous_shiftedEulerConnection (A : Matrix (Fin k) (Fin k) (PS m CC)) (γ : CC) : Continuous (shiftedEulerConnection A γ) :=
  continuous_pi fun i => (((continuous_Eu _).comp (continuous_apply i)).add
    ((continuous_apply i).comp (continuous_mulVec_series A))).sub (continuous_const.mul (continuous_apply i))

theorem Eu_X_zero_pow (n : ℕ) : WeightedEulerOperator (Fin.cons 1 0) (X 0 ^ n : PS m CC) = C (n : CC) * X 0 ^ n := by
  cases n with
  | zero => simp [seriesEuler_one]
  | succ n =>
    rw [seriesEuler_pow_succ, seriesEuler_X, map_natCast]
    simp only [Fin.cons_zero, Int.cast_one]
    ring

theorem shiftedEulerConnection_monomial_smul (A : Matrix (Fin k) (Fin k) (PS m CC)) (γ c : CC) (n : ℕ) (y : Fin k → PS m CC) (i : Fin k) :
    shiftedEulerConnection A γ ((C c * X 0 ^ n : PS m CC) • y) i = C c * (C (n : CC) * X 0 ^ n * y i + X 0 ^ n * shiftedEulerConnection A γ y i) := by
  simp only [shiftedEulerConnection_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, seriesEuler_mul, seriesEuler_C, Eu_X_zero_pow]
  ring

theorem mulVec_eq_zero_of_hasSum_smul (L : Matrix (Fin k') (Fin k) (PS m CC)) {u : ℕ → Fin k → PS m CC} (hu : ∀ j, L *ᵥ u j = 0)
    {c : ℕ → PS m CC} {g : Fin k → PS m CC} (hg : HasSum (fun n => c n • u n) g) : L *ᵥ g = 0 := by
  have := hg.map (mulVecLin L) (continuous_mulVec_series L)
  simp only [Function.comp_def, mulVecLin_apply, mulVec_smul, hu, smul_zero] at this
  exact this.unique hasSum_zero

variable [CharZero CC]

theorem shiftedEulerConnection_eq_zero_of_hasSum (A : Matrix (Fin k) (Fin k) (PS m CC)) (γ : CC) {u : ℕ → Fin k → PS m CC}
    (hu : ∀ j i, X 0 * u (j + 1) i = shiftedEulerConnection A γ (u j) i) {g : Fin k → PS m CC}
    (hg : HasSum (fun n : ℕ => (C ((-1) ^ n / (n.factorial : CC)) * X 0 ^ n : PS m CC) • u n) g) :
    shiftedEulerConnection A γ g = 0 := by
  funext i
  have h1 := (Pi.hasSum.mp (hg.map (shiftedEulerConnection A γ) (continuous_shiftedEulerConnection A γ)) i).tendsto_sum_nat
  let z : ℕ → PS m CC := fun n => X 0 ^ n * (C ((-1) ^ n / (n.factorial : CC) * n) * u n i)
  have e : ∀ n : ℕ, shiftedEulerConnection A γ ((C ((-1) ^ n / (n.factorial : CC)) * X 0 ^ n : PS m CC) • u n) i =
      z n - z (n + 1) := fun n => by
    have e1 : (-1) ^ (n + 1) / ((n + 1).factorial : CC) * ((n + 1 : ℕ) : CC) = -((-1) ^ n / (n.factorial : CC)) := by
      have h2 : ((n + 1 : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
      have h3 : (n.factorial : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
      ring
    simp only [z]
    rw [shiftedEulerConnection_monomial_smul, ← hu, e1, map_neg, map_mul]
    ring
  simp only [Function.comp_def, e, Finset.sum_range_sub'] at h1
  have h2 := (X_tend fun n => C ((-1) ^ n / (n.factorial : CC) * n) * u n i).const_sub (z 0)
  rw [tendsto_nhds_unique h1 h2]
  simp [z]

theorem sum_antidiagonal_exp_coeff_eq_ite (n : ℕ) : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
    (1 : CC) ^ x.1 / (x.1.factorial : CC) * ((-1) ^ x.2 / (x.2.factorial : CC)) = if n = 0 then 1 else 0 := by
  have h3 : ∀ a : ℕ, (a.factorial : CC) ≠ 0 := fun a => Nat.cast_ne_zero.mpr a.factorial_ne_zero
  have e := (Commute.all (1 : CC) (-1)).add_pow' n
  have e2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (1 : CC) ^ x.1 / (x.1.factorial : CC) * ((-1) ^ x.2 / (x.2.factorial : CC)) = (1 + -1) ^ n / n.factorial := by
    rw [e, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, nsmul_eq_mul, Nat.cast_add_choose CC]
    have h4 := h3 x.1
    have h5 := h3 x.2
    have h6 := h3 (x.1 + x.2)
    field_simp
  rw [e2]
  cases n <;> simp

theorem hasSum_exp_series_inversion [CompleteSpace CC] {y w : ℕ → PS m CC}
    (hw : ∀ j, HasSum (fun n : ℕ => C ((-1) ^ n / (n.factorial : CC)) * (X 0 ^ n * y (j + n))) (w j)) :
    HasSum (fun j : ℕ => C (1 ^ j / (j.factorial : CC)) * (X 0 ^ j * w j)) (y 0) := by
  let t : ℕ × ℕ → PS m CC := fun x => C (1 ^ x.1 / (x.1.factorial : CC)) *
    (X 0 ^ x.1 * (C ((-1) ^ x.2 / (x.2.factorial : CC)) * (X 0 ^ x.2 * y (x.1 + x.2))))
  have et : ∀ x, t x = X 0 ^ (x.1 + x.2) * (C (1 ^ x.1 / (x.1.factorial : CC) *
      ((-1) ^ x.2 / (x.2.factorial : CC))) * y (x.1 + x.2)) := fun x => by
    simp only [t, map_mul]; ring
  have hs : Summable t := WithPiTopology.summable_iff_summable_coeff.mpr fun I =>
    summable_of_ne_finset_zero (s := Finset.range (I 0 + 1) ×ˢ Finset.range (I 0 + 1)) fun x hx => by
      rw [et]
      refine X_pow_dvd_iff.mp (dvd_mul_right _ _) I ?_
      simp only [Finset.mem_product, Finset.mem_range] at hx
      omega
  obtain ⟨S, hS⟩ := hs
  have h0 : ∀ j, HasSum (fun n => t (j, n)) (C (1 ^ j / (j.factorial : CC)) * (X 0 ^ j * w j)) := fun j =>
    ((hw j).mul_left (X 0 ^ j)).mul_left (C (1 ^ j / (j.factorial : CC)))
  have h1 := hS.prod_fiberwise h0
  have h4 : ∀ n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, t x = if n = 0 then y 0 else 0 := fun n => by
    have h5 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, t x = X 0 ^ n * (C (1 ^ x.1 / (x.1.factorial : CC) *
        ((-1) ^ x.2 / (x.2.factorial : CC))) * y n) := fun x hx => by
      rw [et, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    rw [Finset.sum_congr rfl h5, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, sum_antidiagonal_exp_coeff_eq_ite]
    split_ifs with hn
    · subst hn; simp
    · simp
  clear_value t
  have h2 : HasSum (fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, t x) S :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hS).sigma
      fun n => (Finset.HasAntidiagonal.antidiagonal n).hasSum t
  simp only [h4] at h2
  rwa [h2.unique (hasSum_ite_eq 0 (y 0))] at h1

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
