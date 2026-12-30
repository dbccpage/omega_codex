import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CentralFiniteOrder
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {R : Type} [Field R]

def InverseEulerPolynomial (A : Multiset R) : R[X] := (A.map fun a => 1 - C a * X).prod

theorem completeHomogeneous_generating_eq_prod (A : Multiset R) : PowerSeries.mk (FunctionFieldLFunctionRoots.hC A) = (A.map fun a => PowerSeries.mk fun n => a ^ n).prod := by
  ext n; rw [PowerSeries.coeff_mk]; rfl

theorem inverseEulerPolynomial_mul_mk_hC_eq_one (A : Multiset R) : (InverseEulerPolynomial A : PowerSeries R) * PowerSeries.mk (FunctionFieldLFunctionRoots.hC A) = 1 := by
  rw [completeHomogeneous_generating_eq_prod, InverseEulerPolynomial]
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul]
    rw [mul_mul_mul_comm, ih, mul_one]
    ext n
    cases n <;> simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ', PowerSeries.coeff_one]

theorem inverseEulerPolynomial_ne_zero (A : Multiset R) : InverseEulerPolynomial A ≠ 0 := fun e => by
  have := inverseEulerPolynomial_mul_mk_hC_eq_one A
  simp [e] at this

theorem roots_inverseEulerPolynomial (A : Multiset R) (h : 0 ∉ A) : (InverseEulerPolynomial A).roots = A.map (·⁻¹) := by
  induction A using Multiset.induction_on with
  | empty => simp [InverseEulerPolynomial]
  | cons a A ih =>
    have n := inverseEulerPolynomial_ne_zero (a ::ₘ A)
    simp only [Multiset.mem_cons, not_or] at h
    have a0 : a ≠ 0 := fun e => h.1 e.symm
    simp only [InverseEulerPolynomial, Multiset.map_cons, Multiset.prod_cons] at n ih ⊢
    have : 1 - C a * X = C (-a) * (X - C a⁻¹) := by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ a0]; simp; ring
    rw [roots_mul n, ih h.2, this, roots_C_mul _ (neg_ne_zero.2 a0), roots_X_sub_C, Multiset.singleton_add]

theorem le_of_completeHomogeneous_series_eq_mul {A A' : Multiset R} (h : 0 ∉ A) (h' : 0 ∉ A') {b : ℕ} {T : PowerSeries R} (hT : ∀ j, b < j → PowerSeries.coeff j T = 0)
    (e : PowerSeries.mk (FunctionFieldLFunctionRoots.hC A') = T * PowerSeries.mk (FunctionFieldLFunctionRoots.hC A)) : A' ≤ A := by
  have e1 : (PowerSeries.trunc (b + 1) T : PowerSeries R) = T := by
    ext j
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with c
    exacts [rfl, (hT j (by omega)).symm]
  have e2 : InverseEulerPolynomial A = InverseEulerPolynomial A' * PowerSeries.trunc (b + 1) T := by
    apply Polynomial.coe_injective
    simp only [Polynomial.coe_mul, e1]
    linear_combination (InverseEulerPolynomial A : PowerSeries R) * (InverseEulerPolynomial A' : PowerSeries R) * e - (InverseEulerPolynomial A : PowerSeries R) * inverseEulerPolynomial_mul_mk_hC_eq_one A' +
      (InverseEulerPolynomial A' : PowerSeries R) * T * inverseEulerPolynomial_mul_mk_hC_eq_one A
  have := roots.le_of_dvd (inverseEulerPolynomial_ne_zero A) ⟨_, e2⟩
  rwa [roots_inverseEulerPolynomial A h, roots_inverseEulerPolynomial A' h', Multiset.map_le_map_iff inv_injective] at this

theorem exists_gt_completeHomogeneous_ne_zero {A : Multiset R} (h : 0 ∉ A) (h0 : A ≠ 0) (b : ℕ) : ∃ n, b < n ∧ FunctionFieldLFunctionRoots.hC A n ≠ 0 := by
  by_contra! c
  refine h0 (Multiset.le_zero.1 (le_of_completeHomogeneous_series_eq_mul (by simp) h (T := PowerSeries.mk (FunctionFieldLFunctionRoots.hC A)) (b := b) (by simpa using c) ?_))
  rw [completeHomogeneous_generating_eq_prod 0]; simp

theorem eq_completeHomogeneous_mul_of_convolution {A B : Multiset R} (z : ℕ → R) (c : R) (e : ∀ n, ∑ m ∈ Finset.range (n + 1), FunctionFieldLFunctionRoots.hC A m * z (n - m) = FunctionFieldLFunctionRoots.hC (A + B) n * c) (n : ℕ) :
    z n = FunctionFieldLFunctionRoots.hC B n * c := by
  have e1 : PowerSeries.mk (FunctionFieldLFunctionRoots.hC A) * PowerSeries.mk z = PowerSeries.mk (FunctionFieldLFunctionRoots.hC (A + B)) * PowerSeries.C c := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa using e n
  rw [completeHomogeneous_generating_eq_prod (A + B), Multiset.map_add, Multiset.prod_add, ← completeHomogeneous_generating_eq_prod, ← completeHomogeneous_generating_eq_prod, mul_assoc] at e1
  have := congrArg (PowerSeries.coeff n) (mul_left_cancel₀ (right_ne_zero_of_mul_eq_one (inverseEulerPolynomial_mul_mk_hC_eq_one A)) e1)
  simpa using this

theorem exists_eigenvector_mod_of_aeval_mem [IsAlgClosed R] {M : Type} [AddCommGroup M] [Module R M] (s : Module.End R M) (U : M → Prop) (Z : Submodule R M)
    (hU : ∀ G (r : R), U G → U (s G - r • G)) (n : ℕ) : ∀ p : R[X], p.natDegree = n → p ≠ 0 → ∀ G, U G → G ∉ Z → aeval s p G ∈ Z →
    ∃ (G : M) (r : R), U G ∧ G ∉ Z ∧ s G - r • G ∈ Z := by
  induction n with
  | zero =>
    intro p hp p0 G _ gz h
    rw [eq_C_of_natDegree_eq_zero hp] at p0 h
    simp only [aeval_C, Module.algebraMap_end_apply] at h
    exact (gz ((Z.smul_mem_iff (by simpa using p0)).1 h)).elim
  | succ n ih =>
    intro p hp p0 G gu gz h
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by rw [degree_eq_natDegree p0, hp]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hr
    by_cases c : s G - r • G ∈ Z
    · exact ⟨G, r, gu, gz, c⟩
    · have q0 := right_ne_zero_of_mul p0
      rw [natDegree_mul (X_sub_C_ne_zero r) q0, natDegree_X_sub_C] at hp
      refine ih q (by omega) q0 _ (hU G r gu) c ?_
      rw [mul_comm, map_mul] at h
      simpa using h

theorem exists_polynomial_mul_local_series (zm : Lo.ZMu) {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {ψ : AddChar K R} (fr : Lo.Fr O π ψ) {k : ℕ}
    (W : ℕ → GL (Fin k) K → R) (rk : ∀ m, Lo.IsRightIntegralInvariant₄ O (W m)) (h H : ℕ → R)
    (e : ∀ n g, ∑ m ∈ Finset.range (n + 1), h m * Lo.Zn O π (n - m) (W m) g = H n * W 0 g) :
    ∃ T : PowerSeries R, (∀ j, k < j → PowerSeries.coeff j T = 0) ∧ (PowerSeries.mk fun n => h n * W n 1) = T * PowerSeries.mk H := by
  have z := zm K O π R ψ k fr
  have s : ∀ j, ∃ F : Finset (GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup O k), ∀ W : GL (Fin k) K → R, Lo.LocalHeckeOperator₄ O π j W 1 = ∑ c ∈ F, W (1 * c.out) := fun j =>
    ⟨_, fun W1 => hecke_operator_eq_sum (Y := LocalHeckeDoubleCoset O π k j) ((z (W 0) j 1 (rk 0)).1.subset fun c hc => hc.1) W1 1⟩
  refine ⟨PowerSeries.mk fun j => (-1) ^ j * (Nat.card (Lo.κ O) : R) ^ j.choose 2 * Lo.LocalHeckeOperator₄ O π j (W 0) 1, fun j hj => by
    rw [PowerSeries.coeff_mk, tj_eq_zero_of_lt fr.2.1 hj, mul_zero], ?_⟩
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  have a : ∀ j l, Lo.LocalHeckeOperator₄ O π j (W 0) 1 * H l = ∑ m ∈ Finset.range (l + 1), h m * Lo.LocalHeckeOperator₄ O π j (Lo.Zn O π (l - m) (W m)) 1 := fun j l => by
    obtain ⟨F, hF⟩ := s j
    simp only [hF, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [e, mul_comm]
  simp only [mul_assoc _ (Lo.LocalHeckeOperator₄ O π _ (W 0) 1), a, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun m => Finset.range (n - m + 1)) (by simp only [Finset.mem_range]; omega)]
  have b : ∀ m, ∑ j ∈ Finset.range (n - m + 1), (-1) ^ j * (Nat.card (Lo.κ O) : R) ^ j.choose 2 * (h m * Lo.LocalHeckeOperator₄ O π j (Lo.Zn O π (n - j - m) (W m)) 1) =
      h m * if n - m = 0 then W m 1 else 0 := fun m => by
    rw [← (z (W m) (n - m) 1 (rk m)).2.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.sub_right_comm]; ring
  simp only [b]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by rw [if_neg (by have := Finset.mem_range.1 hm; omega), mul_zero]]
  simp
end PadicSections.G.FunctionFieldLanglands.B2
