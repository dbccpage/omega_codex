import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
variable {k : Type} [Field k] {α β : k} {f g : PolynomialPowerSeries k⟦X⟧} {i n j N : ℕ}
def kc (i n j : ℕ) : PolynomialPowerSeries k⟦X⟧ →ₗ[k] k := ⟨⟨cf i n j, fun _ _ => by simp [cf]⟩, fun c f => by simp [cf, show coeff j (c • f) = c • coeff j f from rfl]⟩
theorem polynomialPowerSeries_coeff_ext (h : ∀ i n j, cf i n j f = cf i n j g) : f = g := PowerSeries.ext fun j => Polynomial.ext fun n => PowerSeries.ext fun i => h i n j
@[simp] theorem polynomialPowerSeries_coeff_zero : cf i n j (0 : PolynomialPowerSeries k⟦X⟧) = 0 := (kc i n j).map_zero
@[simp] theorem polynomialPowerSeries_coeff_add : cf i n j (f + g) = cf i n j f + cf i n j g := (kc i n j).map_add f g
@[simp] theorem polynomialPowerSeries_coeff_sub : cf i n j (f - g) = cf i n j f - cf i n j g := (kc i n j).map_sub f g
@[simp] theorem polynomialPowerSeries_coeff_neg : cf i n j (-f) = -cf i n j f := (kc i n j).map_neg f
@[simp] theorem polynomialPowerSeries_coeff_smul (c : k) : cf i n j (c • f) = c * cf i n j f := (kc i n j).map_smul c f
@[simp] theorem polynomialPowerSeries_coeff_sum {I : Type} (s : Finset I) (f : I → PolynomialPowerSeries k⟦X⟧) : cf i n j (∑ a ∈ s, f a) = ∑ a ∈ s, cf i n j (f a) := map_sum (kc i n j) f s
theorem polynomialPowerSeries_coeff_mul : cf i n j (f * g) = ∑ c ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i, cf a.1 b.1 c.1 f * cf a.2 b.2 c.2 g := by
  simp only [cf, coeff_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_mul, map_sum]
@[simp] theorem cf_zero_X_mul : cf i n 0 (X * f) = 0 := by simp [cf]
@[simp] theorem cf_succ_X_mul : cf i n (j + 1) (X * f) = cf i n j f := by simp [cf, coeff_succ_X_mul]
theorem exists_bound_cf_eq_zero (f : PolynomialPowerSeries k⟦X⟧) (N : ℕ) : ∃ d, ∀ n ≥ d, ∀ i, ∀ j < N, cf i n j f = 0 := ⟨(Finset.range N).sup (fun j => (coeff j f).natDegree) + 1, fun n l i j o => by
  rw [cf, Polynomial.coeff_eq_zero_of_natDegree_lt ((Finset.le_sup (f := fun j => (coeff j f).natDegree) (Finset.mem_range.2 o)).trans_lt l), map_zero]⟩
theorem coeff_sum_monomial_apply (φ : k⟦X⟧ → k⟦X⟧) (h : φ 0 = 0) (P : Polynomial k⟦X⟧) : (P.sum fun n a => Polynomial.monomial n (φ a)).coeff n = φ (P.coeff n) := by
  simp only [Polynomial.coeff_sum, Polynomial.coeff_monomial]
  rw [Polynomial.sum, Finset.sum_ite_eq']
  exact ite_eq_left_iff.2 fun o => by rw [Polynomial.notMem_support_iff.1 o, h]
@[simp] theorem cf_dw_eq_succ_mul : cf i n j (dw f) = (i + 1) * cf (i + 1) n j f := by rw [cf, dw, coeff_mk, coeff_sum_monomial_apply _ (map_zero _), coeff_derivative, mul_comm]; rfl
def dl (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := mk fun j => (coeff j f).derivative
@[simp] theorem cf_dl_eq_succ_mul : cf i n j (dl f) = (n + 1) * cf i (n + 1) j f := by
  rw [cf, dl, coeff_mk, Polynomial.coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul, Nat.cast_succ]; rfl
def mu (c : ℕ → ℕ → k) (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := mk fun j => (coeff j f).sum fun n a => .monomial n (mk fun i => c i j * coeff i a)
@[simp] theorem cf_mu_eq_mul (c : ℕ → ℕ → k) : cf i n j (mu c f) = c i j * cf i n j f := by rw [cf, mu, coeff_mk, coeff_sum_monomial_apply _ (by ext; simp), coeff_mk]; rfl
@[simp] theorem cf_D0_eq_weight_mul_add : cf i n j (D0 α β f) = (i * α + j * β) * cf i n j f + (n + 1) * cf i (n + 1) j f := by
  have : cf i n j (C (Polynomial.C (C α * X)) * dw f) = i * α * cf i n j f := by
    rw [cf, coeff_C_mul, Polynomial.coeff_C_mul, mul_assoc, coeff_C_mul]
    cases i
    · simp
    · rw [coeff_succ_X_mul, show coeff _ _ = cf _ n j (dw f) from rfl, cf_dw_eq_succ_mul]; push_cast; ring
  rw [D0, polynomialPowerSeries_coeff_add, this, ← cf_dl_eq_succ_mul, cf, WeightedDerivative, coeff_mk, Polynomial.coeff_add, Polynomial.coeff_smul, map_add, ← map_natCast C, ← map_mul, smul_eq_mul, coeff_C_mul, cf, cf, dl, coeff_mk]
  ring
theorem weightedDerivative_mul {A : Type} [CommRing A] (β : A) (f g : PolynomialPowerSeries A) : WeightedDerivative β (f * g) = WeightedDerivative β f * g + f * WeightedDerivative β g := PowerSeries.ext fun j => by
  simp only [WeightedDerivative, coeff_mk, map_add, coeff_mul, Finset.smul_sum, Polynomial.derivative_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c m => by simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, Nat.cast_add, add_mul, map_add]; ring
theorem polynomialPowerSeries_derivation_mul : dw (f * g) = dw f * g + f * dw g := PowerSeries.ext fun j => Polynomial.ext fun n => by
  simp only [dw, coeff_mk, map_add, coeff_mul, coeff_sum_monomial_apply _ (map_zero (CompatibilityTheory.PowerSeries.derivative k)), Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_mul, map_sum, Derivation.leibniz, ← Finset.sum_add_distrib, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem D0_mul : D0 α β (f * g) = D0 α β f * g + f * D0 α β g := by simp only [D0, weightedDerivative_mul, polynomialPowerSeries_derivation_mul]; ring
variable (α β) in
def DL : Module.End k (PolynomialPowerSeries k⟦X⟧) := ⟨⟨D0 α β, fun _ _ => polynomialPowerSeries_coeff_ext fun _ _ _ => by simp; ring⟩, fun _ _ => polynomialPowerSeries_coeff_ext fun _ _ _ => by simp; ring⟩
theorem HasOrderAtLeast.mul {M : ℕ} (a : HasOrderAtLeast N f) (b : HasOrderAtLeast M g) : HasOrderAtLeast (N + M) (f * g) := fun i n j l => polynomialPowerSeries_coeff_mul.trans (Finset.sum_eq_zero fun c u => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun e w => by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at u w
  rcases lt_or_ge (e.1 + c.1) N with o | o
  · rw [a _ _ _ o, zero_mul]
  · rw [b _ _ _ (by omega), mul_zero])
variable (k N) in
def oI : Ideal (PolynomialPowerSeries k⟦X⟧) := ⟨⟨⟨{f | HasOrderAtLeast N f}, fun a b i n j l => by rw [polynomialPowerSeries_coeff_add, a i n j l, b i n j l, add_zero]⟩, fun _ _ _ _ => polynomialPowerSeries_coeff_zero⟩, fun c f a => zero_add N ▸ HasOrderAtLeast.mul (N := 0) (f := c) nofun a⟩
theorem or_zero (h : ∀ N, HasOrderAtLeast N f) : f = 0 := polynomialPowerSeries_coeff_ext fun i n j => (h _ i n j (Nat.lt_succ_self _)).trans polynomialPowerSeries_coeff_zero.symm
abbrev io : k⟦X⟧⟦X⟧ →+* PolynomialPowerSeries k⟦X⟧ := PowerSeries.map Polynomial.C
abbrev ev : PolynomialPowerSeries k⟦X⟧ →+* k⟦X⟧⟦X⟧ := PowerSeries.map Polynomial.constantCoeff
theorem eval_inclusion_eq_self (a : k⟦X⟧⟦X⟧) : ev (io a) = a := by ext; simp
theorem cf_io_eq_ite (a : k⟦X⟧⟦X⟧) : cf i n j (io a) = if n = 0 then coeff i (coeff j a) else 0 := by simp [cf, Polynomial.coeff_C, apply_ite (coeff i)]
theorem io_ev_eq_self (h : ∀ i n j, cf i n j f ≠ 0 → n = 0) : io (ev f) = f := polynomialPowerSeries_coeff_ext fun i n j => by
  rw [cf_io_eq_ite]
  split_ifs with o
  exacts [o ▸ by simp [cf], (not_not.1 (mt (h i n j) o)).symm]
def lc (m : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := io (mk fun j => (coeff j f).coeff m)
@[simp] theorem cf_lc_eq_ite (m : ℕ) : cf i n j (lc m f) = if n = 0 then cf i m j f else 0 := by rw [lc, cf_io_eq_ite, coeff_mk]; rfl
theorem cf_C_X_pow_mul_lc (m : ℕ) : cf i n j (C (Polynomial.X ^ m) * lc m f) = if n = m then cf i n j f else 0 := by
  rw [cf, coeff_C_mul, lc, coeff_map, coeff_mk, mul_comm, Polynomial.coeff_C_mul_X_pow, apply_ite (coeff i), map_zero]
  exact ite_congr rfl (fun o => o ▸ rfl) fun _ => rfl
theorem or_two (h : HasOrderAtLeast (N + N) f) : ∃ a b, f = io (C X ^ N) * a + io (X ^ N) * b := by
  choose a ha using fun j : Fin N => (Polynomial.C_dvd_iff_dvd_coeff (X ^ N) (coeff j f)).2 fun n => X_pow_dvd_iff.2 fun i l => h i n j (add_lt_add l j.2)
  obtain ⟨b, e⟩ := X_pow_dvd_iff.2 fun j (l : j < N) => show coeff j (f - C (Polynomial.C (X ^ N)) * mk fun j => if l : j < N then a ⟨j, l⟩ else 0) = 0 by
    rw [map_sub, coeff_C_mul, coeff_mk, dif_pos l, ← ha, sub_self]
  exact ⟨_, b, by simpa using eq_add_of_sub_eq' e⟩
theorem dp {R I : Type} [CommRing R] [IsDomain R] [Fintype I] {S : Submodule R (I → R)} {x} (h : ∀ f : R, f ≠ 0 → f • x ∉ S) : ∃ y, (∀ s ∈ S, y ⬝ᵥ s = 0) ∧ y ⬝ᵥ x ≠ 0 := by
  let φ := LocalizedModule.mkLinearMap (nonZeroDivisors R) ((I → R) ⧸ S) ∘ₗ S.mkQ
  obtain ⟨l, o⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff (FractionRing R) (φ x)).1 fun o =>
    ((IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) (LocalizedModule.mkLinearMap _ _) (m := S.mkQ x)).1 o).elim fun c e => h c (nonZeroDivisors.coe_ne_zero c) ((Submodule.Quotient.mk_eq_zero S).1 e))
  obtain ⟨c, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) fun a => l (φ (Pi.single a 1))
  choose y hy using e
  have : ∀ s, algebraMap R (FractionRing R) (y ⬝ᵥ s) = c.1 • l (φ s) := fun s => by
    conv_rhs => rw [pi_eq_sum_univ' s]
    simp only [dotProduct, map_sum, map_mul, hy, Finset.smul_sum, map_smul, LinearMap.map_smul_of_tower]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm, ← Algebra.smul_def, smul_comm]
  exact ⟨y, fun s m => IsFractionRing.injective R (FractionRing R) (by simp [this, φ, (Submodule.Quotient.mk_eq_zero S).2 m]),
    fun z => smul_ne_zero (nonZeroDivisors.coe_ne_zero c) o (by rw [← this, z, map_zero])⟩
variable {r s : ℕ} {μ : Fin r → k} {ν : Fin s → k}
variable (α β μ) in
def wt (c : k) (x : Fin r → PolynomialPowerSeries k⟦X⟧) : Fin r → PolynomialPowerSeries k⟦X⟧ := fun a => mu (fun i j => if i * α + j * β + μ a = c then 1 else 0) (x a)
@[simp] theorem cf_wt_eq_ite (c : k) (x : Fin r → PolynomialPowerSeries k⟦X⟧) (a) : cf i n j (wt α β μ c x a) = if i * α + j * β + μ a = c then cf i n j (x a) else 0 := by simp [wt]
theorem IsWeightZeroMatrix.wt {B} (h : IsWeightZeroMatrix α β μ ν B) (c : k) (x) : wt α β μ c (B *ᵥ x) = B *ᵥ wt α β ν c x := funext fun a => polynomialPowerSeries_coeff_ext fun i n j => by
  rw [P.wt, cf_mu_eq_mul]
  simp only [mulVec, dotProduct, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_mul, Finset.mul_sum, cf_wt_eq_ite]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u o => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w o' => ?_
  obtain e | e := eq_or_ne (cf w.1 v.1 u.1 (B a b)) 0
  · simp [e]
  rw [← (h _ _ _ _ _ e).2, ← Finset.HasAntidiagonal.mem_antidiagonal.1 o, ← Finset.HasAntidiagonal.mem_antidiagonal.1 o', show ((w.1 + w.2 : ℕ) : k) * α + (u.1 + u.2 : ℕ) * β + μ a = w.2 * α + u.2 * β + (w.1 * α + u.1 * β + μ a) by push_cast; ring]
  simp
theorem IsWeightZeroMatrix.io {B} (h : IsWeightZeroMatrix α β μ ν B) : (B.map ev).map io = B := Matrix.ext fun a b => io_ev_eq_self fun i n j o => (h a b i n j o).1
end ProPGrothendieck.SO.P
