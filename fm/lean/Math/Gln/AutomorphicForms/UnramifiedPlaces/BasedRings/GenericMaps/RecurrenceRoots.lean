import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Kronecker.Permutation
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.G
open Finset Filter Topology Polynomial ChamberAlternants BasedRingRigidity.K
theorem abel (g : ℕ → ℝ) {c : ℝ} (c0 : 0 < c) (hc : ∀ m, c ≤ g m) (sub : ∀ r : ℝ, 1 < r → ∃ C, ∀ m, g m ≤ C * r ^ m) (s : Finset ℕ) (ρ : ℕ → ℝ)
    (h : ∀ m, ∑ k ∈ s, ρ k * g (m + k) = 0) : ∑ k ∈ s, ρ k = 0 := by
  let F : ℝ → ℝ := fun X => ∑ k ∈ s, ρ k / X ^ k
  let U : ℝ → ℝ := fun X => ∑ k ∈ s, ρ k / X ^ k * ∑ m ∈ range k, g m * X ^ m
  have key : ∀ X ∈ Set.Ioo (0 : ℝ) 1, |F X| * c ≤ |U X| * (1 - X) := by
    rintro X ⟨X0, X1⟩
    obtain ⟨r, r1, rX⟩ := exists_between ((one_lt_div X0).2 X1)
    obtain ⟨C, hC⟩ := sub r r1
    have sm : Summable fun m => g m * X ^ m := .of_nonneg_of_le (fun m => mul_nonneg (c0.le.trans (hc m)) (by positivity))
      (fun m => (mul_le_mul_of_nonneg_right (hC m) (by positivity)).trans_eq (by rw [mul_pow]; ring))
      ((summable_geometric_of_lt_one (by positivity) ((lt_div_iff₀ X0).1 rX)).mul_left C)
    obtain ⟨T, sm⟩ := sm
    have lo : c * (1 - X)⁻¹ ≤ T := hasSum_le (fun m => mul_le_mul_of_nonneg_right (hc m) (by positivity)) ((hasSum_geometric_of_lt_one X0.le X1).mul_left c) sm
    have e : F X * T = U X := by
      have := hasSum_sum (s := s) fun k _ => ((hasSum_nat_add_iff' k).2 sm).mul_left (ρ k / X ^ k)
      have z : ∀ m, ∑ k ∈ s, ρ k / X ^ k * (g (m + k) * X ^ (m + k)) = 0 := fun m => by
        rw [← zero_mul (X ^ m), ← h m, sum_mul]; exact sum_congr rfl fun k _ => by rw [pow_add]; field_simp
      simp only [z] at this
      have := this.unique hasSum_zero
      simpa only [F, U, sum_mul, mul_sub, sum_sub_distrib, sub_eq_zero] using this
    have p : 0 < 1 - X := sub_pos.2 X1
    rw [← e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_inv_le_iff₀ p).1 (lo.trans (le_abs_self T))) (abs_nonneg _)
  have cF : ContinuousAt (fun X => |F X| * c) 1 := by
    refine .mul (.abs (tendsto_finset_sum _ fun k _ => ?_)) continuousAt_const
    exact ContinuousAt.div continuousAt_const (by fun_prop) (by simp)
  have cU : ContinuousAt (fun X => |U X| * (1 - X)) 1 := by
    refine .mul (.abs (tendsto_finset_sum _ fun k _ => ?_)) (by fun_prop)
    exact ContinuousAt.mul (ContinuousAt.div continuousAt_const (by fun_prop) (by simp)) (by fun_prop)
  have := le_of_tendsto_of_tendsto (cF.tendsto.mono_left nhdsWithin_le_nhds) (cU.tendsto.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) key)
  simp only [F, one_pow, div_one, sub_self, mul_zero] at this
  exact abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left this c0)
variable {D : Type*} [CommRing D]
def ap (F : D[X]) (G : ℕ → D) (m : ℕ) : D := F.sum fun k r => r * G (m + k)
theorem ap_add (F Q : D[X]) (G m) : ap (F + Q) G m = ap F G m + ap Q G m := sum_add_index _ _ _ (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem ap_mon (k : ℕ) (r : D) (G m) : ap (monomial k r) G m = r * G (m + k) := sum_monomial_index _ _ (zero_mul _)
theorem ap_lin (t : D) (Q : D[X]) (G m) : ap ((X - C t) * Q) G m = ap Q G (m + 1) - t * ap Q G m := by
  induction Q using Polynomial.induction_on' with
  | add P Q p q => simp only [mul_add, ap_add, p, q]; ring
  | monomial k r =>
    rw [show (X - C t) * monomial k r = monomial (k + 1) r + monomial k (-(t * r)) by rw [sub_mul, X_mul_monomial, C_mul_monomial, map_neg, sub_eq_add_neg]]
    simp only [ap_add, ap_mon, add_assoc, add_comm 1 k]; ring
theorem occ [IsDomain D] (G : ℕ → D) (t : D) (h : ∀ F, (∀ m, ap F G m = 0) → F.IsRoot t) (F : D[X]) (F0 : F ≠ 0) (k : ∀ m, ap F G m = 0) :
    ∃ c ≠ 0, ∃ Q, ∀ m, c * t ^ m = ap Q G m := by
  induction hd : F.natDegree using Nat.strong_induction_on generalizing F with
  | _ d ih =>
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 (h F k)
    have Q0 := right_ne_zero_of_mul F0
    have e : ∀ m, ap Q G 0 * t ^ m = ap Q G m := fun m => m.rec (by simp) fun m p => by
      rw [sub_eq_zero.1 ((ap_lin t Q G m).symm.trans (k m)), ← p, pow_succ]; ring
    by_cases c : ap Q G 0 = 0
    · refine ih Q.natDegree ?_ Q Q0 (fun m => by rw [← e, c, zero_mul]) rfl
      rw [← hd, natDegree_mul (X_sub_C_ne_zero t) Q0, natDegree_X_sub_C]; omega
    · exact ⟨_, c, Q, e⟩
variable {n : ℕ}
def mass (f : WeightLaurentPolynomials n) : ℤ := ∑ a ∈ f.coeff.support, f.coeff a
theorem ev_le {L : Type*} [NormedField L] [NormedAlgebra ℝ L] (e : WeightLaurentPolynomials n →+* L) (f : WeightLaurentPolynomials n) (p : ∀ a, 0 ≤ f.coeff a) {c : ℝ} (u : ∀ a, f.coeff a ≠ 0 → ‖e (tm a)‖ ≤ c) :
    ‖e f‖ ≤ mass f * c := by
  conv_lhs => rw [eq_sum f, map_sum]
  rw [mass, Int.cast_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  rw [map_mul, map_intCast, norm_mul, ← map_intCast (algebraMap ℝ L), norm_algebraMap', Real.norm_of_nonneg (Int.cast_nonneg (p a))]
  exact mul_le_mul_of_nonneg_left (u a (Finsupp.mem_support_iff.1 ha)) (Int.cast_nonneg (p a))
theorem root (i : Fin n) (a : WeightLattice n) (G : ℕ → WeightLaurentPolynomials n) (p : ∀ m ν, 0 ≤ (G m).coeff ν) (top : ∀ m : ℕ, (G m).coeff (a + m • Pi.single i 1) ≠ 0)
    (st : ∀ m ν, (G (m + 1)).coeff ν ≠ 0 → ∃ j, (G m).coeff (ν - Pi.single j 1) ≠ 0) (sub : ∀ r : ℝ, 1 < r → ∃ C, ∀ m, (mass (G m) : ℝ) ≤ C * r ^ m)
    (F : (WeightLaurentPolynomials n)[X]) (k : ∀ m, ap F G m = 0) : F.IsRoot (tm (Pi.single i 1)) := by
  obtain ⟨e, inj, pos, le⟩ := ex_pos i
  set t := e (tm (Pi.single i 1)) with ht
  have t0 : 0 < t := pos _
  obtain ⟨B, B0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ m ν, (G m).coeff ν ≠ 0 → e (tm ν) ≤ B * t ^ m := by
    refine ⟨∑ ν ∈ (G 0).coeff.support, e (tm ν), sum_nonneg fun _ _ => (pos _).le, fun m => m.rec (fun ν h => ?_) fun m ih ν h => ?_⟩
    · simpa using single_le_sum (f := fun ν => e (tm ν)) (fun _ _ => (pos _).le) (Finsupp.mem_support_iff.2 h)
    · obtain ⟨j, hj⟩ := st m ν h
      rw [← sub_add_cancel ν (Pi.single j 1), monomial_add_weight, map_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul (ih _ hj) (le j) (pos _).le ((pos _).le.trans (ih _ hj))
  have := abel (fun m => e (G m) / t ^ m) (pos a) (fun m => ?_) (fun r r1 => ?_) F.support (fun k => e (F.coeff k) * t ^ k) fun m => ?_
  · refine inj ?_
    rw [eval_eq_sum, Polynomial.sum, map_sum, map_zero, ← this]; simp [ht]
  · rw [le_div_iff₀ (pow_pos t0 m), ht, ← map_pow, monomial_pow_eq, ← map_mul, ← monomial_add_weight, eq_sum (G m), map_sum]
    refine le_trans ?_ (single_le_sum (fun ν _ => ?_) (Finsupp.mem_support_iff.2 (top m))) <;> rw [map_mul, map_intCast]
    · exact le_mul_of_one_le_left (pos _).le (by exact_mod_cast (p m _).lt_of_ne' (top m))
    · exact mul_nonneg (Int.cast_nonneg (p m ν)) (pos _).le
  · obtain ⟨C, hC⟩ := sub r r1
    refine ⟨C * B, fun m => (div_le_iff₀ (pow_pos t0 m)).2 ((le_abs_self _).trans ((ev_le e _ (p m) fun ν h => (abs_of_pos (pos ν)).trans_le (hB m ν h)).trans ?_))⟩
    exact (mul_le_mul_of_nonneg_right (hC m) (by positivity)).trans_eq (by ring)
  · have := congrArg (fun x => e x / t ^ m) (k m)
    simp only [ap, Polynomial.sum, map_sum, map_mul, map_zero, zero_div, sum_div] at this
    rw [← this]; exact sum_congr rfl fun k _ => by rw [pow_add]; field_simp
end UnramifiedPlaces.BasedRingRigidity.G
