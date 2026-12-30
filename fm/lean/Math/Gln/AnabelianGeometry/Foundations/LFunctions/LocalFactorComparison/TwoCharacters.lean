import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.Nonvanishing
noncomputable section
open Classical Polynomial Filter
namespace PadicSections.G.FunctionFieldLanglands.TwoCharacters
open ConverseTheoremTwists Cv
variable {Om : Type} [Field Om]
def InverseRootProduct (Y : Multiset Om) (t : Om) : Om := (Y.map fun y => 1 - (y * t)⁻¹).prod
theorem inverseRootProduct_add (Y Y' : Multiset Om) (t : Om) : InverseRootProduct (Y + Y') t = InverseRootProduct Y t * InverseRootProduct Y' t := by simp [InverseRootProduct]
theorem inverseRootProduct_map_mul (Y : Multiset Om) (c t : Om) : InverseRootProduct (Y.map (c * ·)) t = InverseRootProduct Y (c * t) := by simp [InverseRootProduct, mul_assoc, mul_left_comm, mul_comm]
theorem Rv_eq_Lv_map_inv (Y : Multiset Om) (t : Om) : InverseRootProduct Y t = InverseLocalEulerFactorValue (Y.map (·⁻¹)) t⁻¹ := by simp [InverseRootProduct, InverseLocalEulerFactorValue, mul_comm]
theorem Lv_eq_prod_mul_pow_mul_Rv {Y : Multiset Om} (h : 0 ∉ Y) {t : Om} (ht : t ≠ 0) : InverseLocalEulerFactorValue Y t = Y.prod * (-t) ^ Y.card * InverseRootProduct Y t := by
  induction Y using Multiset.induction_on with
  | empty => simp [InverseLocalEulerFactorValue, InverseRootProduct]
  | cons y Y ih =>
    rw [Multiset.mem_cons, not_or] at h
    have := ih h.2
    have y0 : y ≠ 0 := fun e => h.1 e.symm
    simp only [InverseLocalEulerFactorValue, InverseRootProduct, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ] at this ⊢
    rw [this]; field_simp; ring
theorem pow_fin (c : Om) {d : ℕ} (hd : d ≠ 0) : {T : Om | T ^ d = c}.Finite :=
  (nthRoots d c).finite_toSet.subset fun _ h => (mem_nthRoots (Nat.pos_of_ne_zero hd)).2 h
theorem eventually_cofinite_Rv_pow_ne_zero (Y : Multiset Om) {d : ℕ} (hd : d ≠ 0) : ∀ᶠ T in cofinite, InverseRootProduct Y (T ^ d) ≠ 0 := by
  refine (Y.finite_toSet.biUnion fun y _ => pow_fin y⁻¹ hd).subset fun T hT => ?_
  obtain ⟨y, a, b⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 (not_not.1 hT))
  exact Set.mem_biUnion a (eq_inv_of_mul_eq_one_right (inv_eq_one.1 (sub_eq_zero.1 b).symm))
theorem lp_roots {Z : Multiset Om} (h : 0 ∉ Z) : (InverseRootPolynomial 1 (Z.map (·⁻¹))).roots = Z := by
  have : InverseRootPolynomial 1 (Z.map (·⁻¹)) = C (Z.map (-·⁻¹)).prod * (Z.map fun a => X - C a).prod := by
    rw [InverseRootPolynomial, map_one, one_mul, comp_X, map_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg _ (Multiset.map_congr rfl fun y a => ?_)
    have : C y⁻¹ * C y = 1 := by rw [← map_mul, inv_mul_cancel₀ (ne_of_mem_of_not_mem a h), map_one]
    simp only [Function.comp, map_neg]
    linear_combination -this
  rw [this, roots_C_mul _ fun e => Lp_ne (1 : Om) _ (by rw [this, e, map_zero, zero_mul]), roots_multiset_prod_X_sub_C]
theorem inverseRootProduct_inj_of_eventually_eq [Infinite Om] {Z Z' : Multiset Om} (h : 0 ∉ Z) (h' : 0 ∉ Z') {c c' : Om} (c0 : c ≠ 0) {d : ℕ} (hd : d ≠ 0)
    (e : ∀ᶠ T in cofinite, c * InverseRootProduct Z (T ^ d) = c' * InverseRootProduct Z' (T ^ d)) : c = c' ∧ Z = Z' := by
  have : C c * InverseRootPolynomial 1 (Z.map (·⁻¹)) = C c' * InverseRootPolynomial 1 (Z'.map (·⁻¹)) := by
    refine eq_of_infinite_eval_eq _ _ fun f => Set.Finite.infinite_compl e ((f.biUnion fun s _ => pow_fin s⁻¹ hd).subset fun T hT => ?_)
    refine Set.mem_biUnion (x := (T ^ d)⁻¹) ?_ (inv_inv _).symm
    simpa [Lp_eval, ← Rv_eq_Lv_map_inv] using hT
  have a := congrArg (coeff · 0) this
  simp only [coeff_C_mul, Lp_zero, mul_one] at a
  subst a
  exact ⟨rfl, by rw [← lp_roots h, mul_left_cancel₀ (C_ne_zero.2 c0) this, lp_roots h']⟩
theorem sep {Y Y' : Multiset Om} (h : 0 ∉ Y + Y') {ζ : Om} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : (Y + Y').card < n)
    (e : Y + Y'.map (ζ * ·) = Y.map (ζ * ·) + Y') : Y = Y' := by
  have inj := mul_right_injective₀ (hζ.ne_zero (by omega))
  by_contra ne
  obtain ⟨y, hy⟩ := not_forall.1 (mt Multiset.ext.2 ne)
  have st : ∀ i, Y.count (ζ ^ i * y) ≠ Y'.count (ζ ^ i * y) := fun i => by
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      have := congrArg (Multiset.count (ζ * (ζ ^ i * y))) e
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ inj, Multiset.count_map_eq_count' _ _ inj] at this
      rw [pow_succ', mul_assoc]; omega
  have mem : ∀ i, ζ ^ i * y ∈ Y + Y' := fun i => by
    have := st i
    rw [← Multiset.count_pos, Multiset.count_add]; omega
  have y0 : y ≠ 0 := ne_of_mem_of_not_mem (by simpa using mem 0) h
  have := Finset.card_le_card_of_injOn (s := Finset.range n) (t := (Y + Y').toFinset) (fun i => ζ ^ i * y) (fun i _ => Multiset.mem_toFinset.2 (mem i))
    fun i a j b e => hζ.injOn_pow a b (mul_right_cancel₀ y0 e)
  have := Multiset.toFinset_card_le (Y + Y')
  simp only [Finset.card_range] at *
  omega
def nr (T : Om) : Om[X] →* Om where
  toFun p := p.eval T / (p.leadingCoeff * T ^ p.natDegree)
  map_one' := by simp
  map_mul' p q := by
    by_cases a : p = 0
    · simp [a]
    by_cases b : q = 0
    · simp [b]
    rw [eval_mul, leadingCoeff_mul, natDegree_mul a b, pow_add, div_mul_div_comm, mul_mul_mul_comm]
theorem nr_eq {T : Om} (hT : T ≠ 0) {Y : Multiset Om} (h : 0 ∉ Y) {d : ℕ} (hd : d ≠ 0) : nr T (Y.map fun y => 1 - C y * X ^ d).prod = InverseRootProduct Y (T ^ d) := by
  rw [map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun y a => ?_)
  have y0 := ne_of_mem_of_not_mem a h
  have n : (1 - C y * X ^ d : Om[X]).natDegree = d := by
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul_X_pow _ _ y0]
    rw [natDegree_C_mul_X_pow _ _ y0, natDegree_one]; omega
  change eval T (1 - C y * X ^ d) / (coeff (1 - C y * X ^ d) (natDegree (1 - C y * X ^ d)) * T ^ natDegree (1 - C y * X ^ d)) = _
  rw [n]
  simp [coeff_one, hd]; field_simp; ring
theorem product_formula_eval_normalised_at_infinity {I : Type} (R : Finset I) (d : I → ℕ) (hd : ∀ x, d x ≠ 0) {Y Y' : I → Multiset Om} (hY : ∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x) {Bw Bd : Multiset Om} (h : 0 ∉ Bw) (h' : 0 ∉ Bd) {q : Om} (hq : q ≠ 0)
    (e : (Bw.map fun b => 1 - C b * X).prod * ∏ x ∈ R, ((Y' x).map fun y => 1 - C y * X ^ d x).prod = (Bd.map fun b => 1 - C (q / b) * X).prod * ∏ x ∈ R, ((Y x).map fun y => 1 - C y * X ^ d x).prod)
    {T : Om} (hT : T ≠ 0) : InverseLocalEulerFactorValue Bw T * ∏ x ∈ R, InverseRootProduct (Y' x) (T ^ d x) = Bw.prod * (-T) ^ Bw.card * (∏ x ∈ R, InverseRootProduct (Y x) (T ^ d x)) * InverseLocalEulerFactorValue Bd (q * T)⁻¹ := by
  have a := congrArg (nr T) e
  have b := nr_eq hT h one_ne_zero
  have c := nr_eq hT (Y := Bd.map (q / ·)) (by simpa [hq] using h') one_ne_zero
  simp only [pow_one, Multiset.map_map, Function.comp] at b c
  simp only [map_mul, map_prod, b, c, nr_eq hT (hY _).1 (hd _), nr_eq hT (hY _).2 (hd _)] at a
  have : InverseRootProduct (Bd.map (q / ·)) T = InverseLocalEulerFactorValue Bd (q * T)⁻¹ := by
    simp only [InverseRootProduct, InverseLocalEulerFactorValue, Multiset.map_map, Function.comp]
    exact congrArg _ (Multiset.map_congr rfl fun y _ => by field_simp)
  rw [Lv_eq_prod_mul_pow_mul_Rv h hT, mul_assoc, a, this]; ring
theorem eventually_cofinite_Lv_inv_ne_zero (B : Multiset Om) (q : Om) : ∀ᶠ T in cofinite, InverseLocalEulerFactorValue B (q * T)⁻¹ ≠ 0 := by
  have := eventually_cofinite_Rv_pow_ne_zero ((B.map (·⁻¹)).map (q * ·)) one_ne_zero
  simpa only [inverseRootProduct_map_mul, Rv_eq_Lv_map_inv (B.map _) (q * _), Multiset.map_map (·⁻¹), Function.comp_def, inv_inv, Multiset.map_id', pow_one] using this
theorem powerSeries_rescale_coe_eq_comp (c : Om) (p : Om[X]) : PowerSeries.rescale c (p : PowerSeries Om) = (p.comp (C c * X) : Om[X]) := by
  ext i; rw [PowerSeries.coeff_rescale, coeff_coe, coeff_coe, comp_C_mul_X_coeff, mul_comm]
theorem cross {M₁ M₂ N₁ N₂ Γ : PowerSeries Om} {w₁ w₂ c : Om} {a : ℤ} {E₁ E₂ G₁ G₂ L₁ L₂ P₁ P₂ : Om[X]}
    (h₁ : ∀ e, zc M₁ e = w₁ * zc (PowerSeries.rescale c N₁ * Γ) (a - e)) (h₂ : ∀ e, zc M₂ e = w₂ * zc (PowerSeries.rescale c N₂ * Γ) (a - e))
    (e₁ : M₁ * E₁ = L₁) (e₂ : M₂ * E₂ = L₂) (g₁ : N₁ * G₁ = P₁) (g₂ : N₂ * G₂ = P₂) {T : Om} (hT : T ≠ 0) :
    L₁.eval T * E₂.eval T * G₁.eval (c * T⁻¹) * w₂ * P₂.eval (c * T⁻¹) = L₂.eval T * E₁.eval T * G₂.eval (c * T⁻¹) * w₁ * P₁.eval (c * T⁻¹) := by
  simp only [← zc_C_mul_eq_mul] at h₁ h₂
  obtain ⟨p₁, q₁, rfl, a₁, b₁⟩ := le_conv (Om := Om) _ _ a h₁
  obtain ⟨p₂, q₂, rfl, a₂, b₂⟩ := le_conv (Om := Om) _ _ a h₂
  have r₁ := congrArg (PowerSeries.rescale c) g₁
  have r₂ := congrArg (PowerSeries.rescale c) g₂
  rw [map_mul, powerSeries_rescale_coe_eq_comp, powerSeries_rescale_coe_eq_comp] at r₁ r₂
  have : q₁ * G₁.comp (C c * X) * C w₂ * P₂.comp (C c * X) = q₂ * G₂.comp (C c * X) * C w₁ * P₁.comp (C c * X) := by
    rw [← coe_inj]
    simp only [coe_mul, coe_C, ← a₁, ← a₂, ← r₁, ← r₂]; ring
  have k := congrArg (eval T⁻¹) this
  rw [← coe_mul, coe_inj] at e₁ e₂
  have c₁ := b₁ T hT
  have c₂ := b₂ T hT
  simp only [Algebra.algebraMap_self, RingHom.id_apply, eval_mul, eval_comp, eval_C, eval_X, ← e₁, ← e₂] at k c₁ c₂ ⊢
  rw [c₁, c₂]
  linear_combination (T ^ a * E₁.eval T * E₂.eval T) * k
theorem two [Infinite Om] {I : Type} {R : Finset I} {z : I} (hz : z ∈ R) (d : I → ℕ) (hd : ∀ x, d x ≠ 0) {Y Y' : I → Multiset Om} (hY : ∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x) {χ₁ χ₂ : I → Om} {ζ : Om} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (χ0 : χ₁ z ≠ 0) (h1 : χ₂ z = ζ * χ₁ z) (h2 : ∀ x ∈ R, x ≠ z → χ₂ x = χ₁ x) {A B₁ B₂ D₁ D₂ : Multiset Om} (A0 : 0 ∉ A) (b0 : 0 ∉ B₁) (hc : B₂.card = B₁.card)
    {q w₁ w₂ : Om} (hq : q ≠ 0) (w0 : w₂ ≠ 0) (hn : (Y z).card + (Y' z).card + 2 * A.card < n)
    (p₁ : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B₁ T * ∏ x ∈ R, InverseRootProduct (Y' x) (χ₁ x * T ^ d x) = B₁.prod * (-T) ^ B₁.card * (∏ x ∈ R, InverseRootProduct (Y x) (χ₁ x * T ^ d x)) * InverseLocalEulerFactorValue D₁ (q * T)⁻¹)
    (p₂ : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B₂ T * ∏ x ∈ R, InverseRootProduct (Y' x) (χ₂ x * T ^ d x) = B₂.prod * (-T) ^ B₂.card * (∏ x ∈ R, InverseRootProduct (Y x) (χ₂ x * T ^ d x)) * InverseLocalEulerFactorValue D₂ (q * T)⁻¹)
    (cr : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B₁ T * InverseLocalEulerFactorValue A (χ₂ z * T ^ d z) * InverseRootProduct A (q ^ d z * (χ₁ z * T ^ d z)) * w₂ * InverseLocalEulerFactorValue D₂ (q * T)⁻¹ =
      InverseLocalEulerFactorValue B₂ T * InverseLocalEulerFactorValue A (χ₁ z * T ^ d z) * InverseRootProduct A (q ^ d z * (χ₂ z * T ^ d z)) * w₁ * InverseLocalEulerFactorValue D₁ (q * T)⁻¹) :
    B₁.prod * w₂ * ζ ^ A.card = B₂.prod * w₁ ∧ Y z + A.map (q ^ d z * ·) = Y' z + A := by
  have ζ0 := hζ.ne_zero (by omega)
  have m0 : ∀ {Z : Multiset Om} {c : Om}, c ≠ 0 → 0 ∉ Z → 0 ∉ Z.map (c * ·) := fun a b => by simpa [a] using b
  have z1 : 0 ∉ Y z + A.map (q ^ d z * ·) := by rw [Multiset.mem_add, not_or]; exact ⟨(hY z).1, m0 (pow_ne_zero _ hq) A0⟩
  have z2 : 0 ∉ Y' z + A := by rw [Multiset.mem_add, not_or]; exact ⟨(hY z).2, A0⟩
  have := inverseRootProduct_inj_of_eventually_eq (Z := (Y z + A.map (q ^ d z * ·) + (Y' z + A).map (ζ * ·)).map (χ₁ z * ·)) (Z' := ((Y z + A.map (q ^ d z * ·)).map (ζ * ·) + (Y' z + A)).map (χ₁ z * ·))
    (m0 χ0 (by rw [Multiset.mem_add, not_or]; exact ⟨z1, m0 ζ0 z2⟩)) (m0 χ0 (by rw [Multiset.mem_add, not_or]; exact ⟨m0 ζ0 z1, z2⟩))
    (c' := B₂.prod * w₁) (mul_ne_zero (mul_ne_zero (Multiset.prod_ne_zero b0) w0) (pow_ne_zero A.card ζ0)) (hd z) ?_
  · exact ⟨this.1, sep (by rw [Multiset.mem_add, not_or]; exact ⟨z1, z2⟩) hζ (by simp; omega) (Multiset.map_injective (mul_right_injective₀ χ0) this.2)⟩
  filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_Lv_inv_ne_zero D₁ q, eventually_cofinite_Lv_inv_ne_zero D₂ q, (eventually_all_finset (R.erase z)).2 fun x _ => eventually_cofinite_Rv_pow_ne_zero ((Y x).map (χ₁ x * ·)) (hd x)] with T hT n1 n2 n3
  have a := p₁ T hT
  have b := p₂ T hT
  have c := cr T hT
  have t0 : χ₁ z * T ^ d z ≠ 0 := mul_ne_zero χ0 (pow_ne_zero _ hT)
  have e : ∀ Y : I → Multiset Om, ∏ x ∈ R.erase z, InverseRootProduct (Y x) (χ₂ x * T ^ d x) = ∏ x ∈ R.erase z, InverseRootProduct (Y x) (χ₁ x * T ^ d x) := fun Y =>
    Finset.prod_congr rfl fun x a => by rw [h2 x (Finset.mem_of_mem_erase a) (Finset.ne_of_mem_erase a)]
  simp only [← Finset.mul_prod_erase R _ hz, e, h1, mul_assoc ζ, hc] at a b c
  rw [Lv_eq_prod_mul_pow_mul_Rv A0 t0, Lv_eq_prod_mul_pow_mul_Rv A0 (mul_ne_zero ζ0 t0), ← mul_neg, mul_pow] at c
  simp only [inverseRootProduct_map_mul, inverseRootProduct_add] at n3 ⊢
  have n4 := Finset.prod_ne_zero_iff.2 n3
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) (mul_ne_zero n4 (pow_ne_zero B₁.card (neg_ne_zero.2 hT))))
    (mul_ne_zero (Multiset.prod_ne_zero A0) (pow_ne_zero A.card (neg_ne_zero.2 t0)))) ?_
  generalize χ₁ z * T ^ d z = t at *
  linear_combination (InverseRootProduct (Y' z) t * InverseRootProduct (Y' z) (ζ * t) * ∏ x ∈ R.erase z, InverseRootProduct (Y' x) (χ₁ x * T ^ d x)) * c
    - (InverseRootProduct (Y' z) (ζ * t) * (A.prod * (ζ ^ A.card * (-t) ^ A.card) * InverseRootProduct A (ζ * t)) * InverseRootProduct A (q ^ d z * t) * w₂ * InverseLocalEulerFactorValue D₂ (q * T)⁻¹) * a
    + (InverseRootProduct (Y' z) t * (A.prod * (-t) ^ A.card * InverseRootProduct A t) * InverseRootProduct A (q ^ d z * (ζ * t)) * w₁ * InverseLocalEulerFactorValue D₁ (q * T)⁻¹) * b
end PadicSections.G.FunctionFieldLanglands.TwoCharacters
