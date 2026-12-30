import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.TwistedRepresentative
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {x : P ka K} {t : K} {A y : Matrix (Fin k) (Fin k) K} {g h : x.1.ValueGroup}

theorem smul_mem_boundedValuationMatrices {a : K} (ha : x.1.valuation a ≤ h) (hy : y ∈ BoundedValuationMatrices k x g) : a • y ∈ BoundedValuationMatrices k x (h * g) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul' ha (hy i j)

theorem sum_charpoly_coeff_smul_pow_eq_zero (A : Matrix (Fin k) (Fin k) K) : ∑ i ∈ Finset.range (k + 1), A.charpoly.coeff i • A ^ i = 0 := by
  have := aeval_self_charpoly A
  rwa [aeval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin] at this

theorem pow_add_mem_boundedValuationMatrices (hc : ∀ i < k, x.1.valuation (A.charpoly.coeff i) ≤ h) (n : ℕ) (hy : ∀ i < k, A ^ (n + i) ∈ BoundedValuationMatrices k x g) :
    A ^ (n + k) ∈ BoundedValuationMatrices k x (h * g) := by
  have e := sum_charpoly_coeff_smul_pow_eq_zero A
  have m := A.charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at m
  rw [Finset.sum_range_succ, m, one_smul] at e
  rw [pow_add, eq_neg_of_add_eq_zero_right e, mul_neg, Finset.mul_sum]
  refine neg_mem (sum_mem fun i hi => ?_)
  rw [mul_smul_comm, ← pow_add]
  exact smul_mem_boundedValuationMatrices (hc i (Finset.mem_range.1 hi)) (hy i (Finset.mem_range.1 hi))

theorem exists_bound_pow_of_charpoly_integral (hF : B.IsFunField ka K) (ht : B.IsUnif x t) (hc : ∀ i < k, x.1.valuation (A.charpoly.coeff i) ≤ 1) :
    ∃ r : ℕ, ∀ n, A ^ n ∈ BoundedValuationMatrices k x (x.1.valuation t ^ (-(r : ℤ))) := by
  choose r hr using fun i : ℕ => exists_mem_boundedValuationMatrices hF ht (A ^ i)
  refine ⟨(Finset.range k).sup r, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n k with h | h
    · exact fun a b => (hr n a b).trans (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ ht) ht.1.le (by
        simpa using Finset.le_sup (f := r) (Finset.mem_range.2 h)))
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
      simpa only [one_mul] using pow_add_mem_boundedValuationMatrices hc n fun i hi => ih _ (by omega)

theorem pow_eventually_bounded_of_charpoly_val_lt_one (hF : B.IsFunField ka K) (ht : B.IsUnif x t) (hc : ∀ i < k, x.1.valuation (A.charpoly.coeff i) < 1) (N : ℕ) :
    ∃ M : ℕ, ∀ n, A ^ (M + n) ∈ BoundedValuationMatrices k x (x.1.valuation t ^ (N : ℤ)) := by
  obtain ⟨r, hr⟩ := exists_bound_pow_of_charpoly_integral hF ht fun i hi => (hc i hi).le
  have : ∀ m n : ℕ, A ^ (m * k + n) ∈ BoundedValuationMatrices k x (x.1.valuation t ^ m * x.1.valuation t ^ (-(r : ℤ))) := fun m => by
    induction m with
    | zero => simpa only [zero_mul, zero_add, pow_zero, one_mul] using hr
    | succ m ih =>
      intro n
      rw [show (m + 1) * k + n = m * k + n + k by ring, pow_succ', mul_assoc]
      exact pow_add_mem_boundedValuationMatrices (fun i hi => ht.2 _ (hc i hi)) _ fun i _ => by rw [add_assoc]; exact ih _
  refine ⟨(N + r) * k, fun n => ?_⟩
  have := this (N + r) n
  rwa [← zpow_natCast (x.1.valuation t), ← zpow_add₀ (valuation_unif_pos₃ ht).ne', Nat.cast_add, add_neg_cancel_right] at this

theorem exists_conj_mem_Kx_of_vd_zero (hF : B.IsFunField ka K) (ht : B.IsUnif x t) {e : GL (Fin k) K} (hd : HasIntegralCharpolyDetValuation x e 0) : ∃ u, u⁻¹ * e * u ∈ Kx k x := by
  have hc := fun i => (x.1.valuation_le_one_iff _).2 (hd.1 i)
  obtain ⟨r, hr⟩ := exists_bound_pow_of_charpoly_integral hF ht fun i _ => hc i
  have h0 : x.1.valuation (e.val.charpoly.coeff 0) = 1 := by
    simpa [det_eq_sign_charpoly_coeff] using hd.2 t ht
  have h1 : e.val.charpoly.coeff 0 ≠ 0 := fun h => by simp [h] at h0
  have key : ∀ m n : ℕ, (e⁻¹ ^ m * e ^ n).val ∈ BoundedValuationMatrices k x (x.1.valuation t ^ (-(r : ℤ))) := fun m => by
    induction m with
    | zero => intro n; rw [pow_zero, one_mul, Units.val_pow_eq_pow_val]; exact hr n
    | succ m ih =>
      have s : ∀ n, (e⁻¹ ^ (m + 1) * e ^ (n + 1)).val ∈ BoundedValuationMatrices k x (x.1.valuation t ^ (-(r : ℤ))) := fun n => by
        rw [pow_succ, pow_succ', mul_assoc, inv_mul_cancel_left]; exact ih n
      rintro (_ | n)
      swap
      · exact s n
      have c := sum_charpoly_coeff_smul_pow_eq_zero e.val
      rw [Finset.sum_range_succ'] at c
      rw [Units.val_mul, Units.val_pow_eq_pow_val e, ← inv_smul_smul₀ h1 (e.val ^ 0), eq_neg_of_add_eq_zero_right c, mul_smul_comm,
        ← one_mul (x.1.valuation t ^ _)]
      refine smul_mem_boundedValuationMatrices (by rw [map_inv₀, h0, inv_one]) ?_
      rw [mul_neg, Finset.mul_sum]
      refine neg_mem (sum_mem fun i _ => ?_)
      rw [mul_smul_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← one_mul (x.1.valuation t ^ _)]
      exact smul_mem_boundedValuationMatrices (hc _) (s i)
  refine lattice_exists_conj_mem_maximalCompact_of_bounded_zpow hF e (t ^ (-(r : ℤ))) fun i => ?_
  rw [map_zpow₀]
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · simpa only [pow_zero, one_mul, zpow_natCast e] using key 0 n
  · simpa only [pow_zero, mul_one, zpow_natCast e, _root_.zpow_neg e, inv_pow e] using key n 0
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
