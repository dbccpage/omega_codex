import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Birkhoff

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

variable {p n : ℕ} [Fact p.Prime] {a b : ℤ} {z z' : PlaneField p}

def intCoeff (a b : ℤ) : Plane p →ₗ[ℤ_[p]] ℤ_[p] :=
  if 0 ≤ a ∧ 0 ≤ b then coeff (.single 0 a.toNat + .single 1 b.toNat) else 0

theorem intCoeff_of_neg (h : a < 0 ∨ b < 0) (f : Plane p) : intCoeff a b f = 0 := by
  simp [intCoeff, show ¬(0 ≤ a ∧ 0 ≤ b) by omega]

theorem intCoeff_eq (d : Fin 2 →₀ ℕ) (ha : a = d 0) (hb : b = d 1) (f : Plane p) :
    intCoeff a b f = coeff d f := by
  have : Finsupp.single 0 (d 0) + .single 1 (d 1) = d := by ext k; fin_cases k <;> simp
  simp [intCoeff, ha, hb, this]

theorem neg_or_exists_exponent (a b : ℤ) : (a < 0 ∨ b < 0) ∨ ∃ d : Fin 2 →₀ ℕ, a = d 0 ∧ b = d 1 :=
  or_iff_not_imp_left.2 fun h => ⟨.single 0 a.toNat + .single 1 b.toNat, by simpa using h⟩

theorem intCoeff_monomial_mul (i j : ℕ) (f : Plane p) :
    intCoeff a b (X 0 ^ i * X 1 ^ j * f) = intCoeff (a - i) (b - j) f := by
  obtain h | ⟨d, ha, hb⟩ := neg_or_exists_exponent a b
  · rw [intCoeff_of_neg h, intCoeff_of_neg (by omega)]
  have le : Finsupp.single 0 i + .single 1 j ≤ d ↔ i ≤ d 0 ∧ j ≤ d 1 := by
    simp [Finsupp.le_def, Fin.forall_fin_two]
  rw [intCoeff_eq d ha hb, X_pow_eq, X_pow_eq, monomial_mul_monomial, coeff_monomial_mul]
  simp only [le, one_mul]
  split_ifs with h
  · exact (intCoeff_eq _ (by simp; omega) (by simp; omega) f).symm
  · exact (intCoeff_of_neg (by omega) f).symm

theorem intCoeff_one : intCoeff a b (1 : Plane p) = if a = 0 ∧ b = 0 then 1 else 0 := by
  obtain h | ⟨d, ha, hb⟩ := neg_or_exists_exponent a b
  · simp [intCoeff_of_neg h, show ¬(a = 0 ∧ b = 0) by omega]
  · rw [intCoeff_eq d ha hb, coeff_one]
    simp [ha, hb, Finsupp.ext_iff, Fin.forall_fin_two]

open Classical in
def laurent (a b : ℤ) (z : PlaneField p) : ℤ_[p] :=
  if h : ∃ t : ℕ × ℕ × Plane p, algebraMap (Plane p) _ (X 0 ^ t.1 * X 1 ^ t.2.1) * z = algebraMap _ _ t.2.2
  then intCoeff (a + h.choose.1) (b + h.choose.2.1) h.choose.2.2 else 0

theorem laurent_eq (i j : ℕ) (f : Plane p)
    (h : algebraMap (Plane p) _ (X 0 ^ i * X 1 ^ j) * z = algebraMap _ _ f) :
    laurent a b z = intCoeff (a + i) (b + j) f := by
  unfold laurent
  split_ifs with e
  swap
  · exact (e ⟨(i, j, f), h⟩).elim
  have h' := e.choose_spec
  generalize e.choose = t at h'
  have : X 0 ^ i * X 1 ^ j * t.2.2 = X 0 ^ t.1 * X 1 ^ t.2.1 * f :=
    IsFractionRing.injective _ (PlaneField p) (by rw [map_mul, map_mul _ _ f, ← h, ← h']; ring)
  have := congrArg (intCoeff (a + i + t.1) (b + j + t.2.1)) this
  rw [intCoeff_monomial_mul, intCoeff_monomial_mul] at this
  convert this using 3 <;> ring

theorem exists_monomial_mul_eq (h : z ∈ away (X 0 * X 1)) :
    ∃ (k : ℕ) (f : Plane p), algebraMap (Plane p) _ (X 0 ^ k * X 1 ^ k) * z = algebraMap _ _ f := by
  obtain ⟨k, f, h⟩ := h
  exact ⟨k, f, by rwa [← mul_pow]⟩

theorem laurent_algebraMap (f : Plane p) : laurent 0 0 (algebraMap _ (PlaneField p) f) = constantCoeff f := by
  rw [laurent_eq 0 0 f (by simp), intCoeff_eq 0 (by simp) (by simp)]; rfl

@[simp]
theorem laurent_zero : laurent a b (0 : PlaneField p) = 0 := by
  rw [laurent_eq 0 0 0 (by simp), map_zero]

theorem laurent_add (h : z ∈ away (X 0 * X 1)) (h' : z' ∈ away (X 0 * X 1)) :
    laurent a b (z + z') = laurent a b z + laurent a b z' := by
  obtain ⟨k, f, h⟩ := exists_monomial_mul_eq h
  obtain ⟨l, g, h'⟩ := exists_monomial_mul_eq h'
  rw [laurent_eq _ _ _ h, laurent_eq _ _ _ h',
    laurent_eq (k + l) (k + l) (X 0 ^ l * X 1 ^ l * f + X 0 ^ k * X 1 ^ k * g)
      (by simp only [map_add, map_mul, map_pow, ← h, ← h']; ring),
    map_add, intCoeff_monomial_mul, intCoeff_monomial_mul]
  congr 3 <;> omega

theorem laurent_smul (c : ℤ_[p]) (h : z ∈ away (X 0 * X 1)) : laurent a b (c • z) = c * laurent a b z := by
  obtain ⟨k, f, h⟩ := exists_monomial_mul_eq h
  rw [laurent_eq _ _ _ h, laurent_eq k k (c • f)
    (by rw [smul_eq_algebraMap_mul, smul_eq_C_mul, map_mul _ _ f, ← h]; ring), map_smul, smul_eq_mul]

theorem laurent_sum {ι : Type} (t : Finset ι) {f : ι → PlaneField p} (h : ∀ i, f i ∈ away (X 0 * X 1)) :
    laurent a b (∑ i ∈ t, f i) = ∑ i ∈ t, laurent a b (f i) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t _ ih => rw [Finset.sum_cons, Finset.sum_cons, laurent_add (h i) (sum_mem fun i _ => h i), ih]

theorem laurent_monomial (i j : ℕ) :
    laurent a b (algebraMap (Plane p) (PlaneField p) (X 0 ^ i * X 1 ^ j))⁻¹ =
      if a + i = 0 ∧ b + j = 0 then 1 else 0 := by
  rw [laurent_eq i j 1 (by rw [map_one, mul_inv_cancel₀ (algebraMap_monomial_ne_zero i j)]), intCoeff_one]

def simplePole (c : ℤ_[p]) : PlaneField p := c • (algebraMap (Plane p) (PlaneField p) (X 0 * X 1))⁻¹

theorem simplePole_mem_polar (c : ℤ_[p]) : simplePole c ∈ polar p :=
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, by simp, by simp⟩)

theorem simplePole_mem (c : ℤ_[p]) : simplePole c ∈ away (X 0 * X 1) := smul_mem_away c (inv_mem_away _)

theorem laurent_simplePole (c : ℤ_[p]) : laurent (-1) (-1) (simplePole c) = c := by
  have := laurent_monomial (p := p) (a := -1) (b := -1) 1 1
  rw [pow_one, pow_one] at this
  rw [simplePole, laurent_smul _ (inv_mem_away _), this]
  simp

theorem laurent_simplePole_mul (c : ℤ_[p]) (h : z ∈ away (X 0 * X 1)) :
    laurent a b (simplePole c * z) = c * laurent (a + 1) (b + 1) z := by
  rw [simplePole, smul_mul_assoc, laurent_smul _ (mul_mem (inv_mem_away _) h)]
  obtain ⟨k, f, h⟩ := exists_monomial_mul_eq h
  have x0 := algebraMap_X_ne_zero (p := p) 0
  have x1 := algebraMap_X_ne_zero (p := p) 1
  rw [laurent_eq _ _ _ h, laurent_eq (k + 1) (k + 1) f
    (by simp only [← h, map_mul, map_pow, pow_succ]; field_simp)]
  congr 3 <;> omega

theorem laurent_of_mem_polar (h : z ∈ polar p) (hab : ¬(a < 0 ∧ b < 0 ∧ (a + b) % 2 = 0)) :
    laurent a b z = 0 := by
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨i, j, ⟨m, hm⟩, rfl⟩ := h
    rw [laurent_monomial, ite_eq_right_iff]
    omega
  | zero => exact laurent_zero
  | add _ _ m m' h h' =>
    rw [laurent_add (mem_evenAway_of_mem_polar m).1 (mem_evenAway_of_mem_polar m').1, h, h', add_zero]
  | smul c _ m h => rw [laurent_smul c (mem_evenAway_of_mem_polar m).1, h, mul_zero]

theorem eq_zero_of_laurent (h : z ∈ away (X 0 * X 1)) (h0 : ∀ a b, laurent a b z = 0) : z = 0 := by
  obtain ⟨k, f, h⟩ := exists_monomial_mul_eq h
  have : f = 0 := MvPowerSeries.ext fun d => by
    have := h0 (d 0 - k) (d 1 - k)
    rwa [laurent_eq _ _ _ h, intCoeff_eq d (by omega) (by omega)] at this
  rwa [this, map_zero, mul_eq_zero_iff_left (algebraMap_monomial_ne_zero k k)] at h

theorem laurent_mul_algebraMap (h : z ∈ away (X 0 * X 1))
    (low : ∀ a' b', a' + b' < a + b → laurent a' b' z = 0) (u : Plane p) :
    laurent a b (z * algebraMap _ _ u) = laurent a b z * constantCoeff u := by
  obtain ⟨k, f, h⟩ := exists_monomial_mul_eq h
  rw [laurent_eq _ _ _ h, laurent_eq k k (f * u) (by rw [← mul_assoc, h, map_mul])]
  obtain neg | ⟨d, ha, hb⟩ := neg_or_exists_exponent (a + k) (b + k)
  · simp [intCoeff_of_neg neg]
  simp only [intCoeff_eq d ha hb]
  refine coeff_mul_of_mem_orderIdeal (mem_orderIdeal.2 fun e he => ?_) u (Nat.lt_add_one _)
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two] at he
  have := low (e 0 - k) (e 1 - k) (by omega)
  rwa [laurent_eq _ _ _ h, intCoeff_eq e (by omega) (by omega)] at this

variable (p n) in
def overlap : Subring (Matrix (Index n) (Index n) (Ambient p n)) :=
  withCoeffsIn (away (X 0 * X 1)).toSubring

variable {M N g : Matrix (Index n) (Index n) (Ambient p n)} {j : ℕ}
  {u : Matrix (Index n) (Index n) (Plane p)} {s : Index n → Transverse p n}

theorem mem_overlap : M ∈ overlap p n ↔ ∀ i k d, coeff d (M i k) ∈ away (X 0 * X 1) := Iff.rfl

theorem IsGauge.mem_overlap {k : Fin 2} (h : IsGauge (X k) u g) : g ∈ overlap p n :=
  Bundle.mem_overlap.2 fun i l d => away_mono (by fin_cases k <;> simp) (h.mem i l d)

def part (a b : ℤ) (M : Matrix (Index n) (Index n) (Ambient p n)) :
    Matrix (Index n) (Index n) (Transverse p n) := fun i k d => laurent a b (coeff d (M i k))

theorem coeff_part (i k d) : coeff d (part a b M i k) = laurent a b (coeff d (M i k)) := rfl

def pole (μ : Matrix (Index n) (Index n) (Transverse p n)) : Matrix (Index n) (Index n) (Ambient p n) :=
  fun i k d => simplePole (coeff d (μ i k))

variable (μ : Matrix (Index n) (Index n) (Transverse p n))

theorem coeff_pole (i k d) : coeff d (pole μ i k) = simplePole (coeff d (μ i k)) := rfl

theorem pole_mem : pole μ ∈ overlap p n := mem_overlap.2 fun _ _ _ => simplePole_mem _

theorem part_pole : part (-1) (-1) (pole μ) = μ := by
  ext i k d
  exact laurent_simplePole _

theorem part_add (h : M ∈ overlap p n) (h' : N ∈ overlap p n) : part a b (M + N) = part a b M + part a b N := by
  ext i k d
  exact laurent_add (h i k d) (h' i k d)

theorem part_pole_mul (h : M ∈ overlap p n) : part a b (pole μ * M) = μ * part (a + 1) (b + 1) M := by
  ext i k d
  rw [mem_overlap] at h
  simp only [coeff_part, Matrix.mul_apply, map_sum, coeff_mul, coeff_pole, ← Finset.sum_product']
  rw [laurent_sum _ fun _ => mul_mem (simplePole_mem _) (h _ _ _)]
  simp only [laurent_simplePole_mul _ (h _ _ _)]

theorem part_mul_pole (h : M ∈ overlap p n) : part a b (M * pole μ) = part (a + 1) (b + 1) M * μ := by
  ext i k d
  rw [mem_overlap] at h
  simp only [coeff_part, Matrix.mul_apply, map_sum, coeff_mul, coeff_pole, ← Finset.sum_product']
  rw [laurent_sum _ fun _ => mul_mem (h _ _ _) (simplePole_mem _)]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, laurent_simplePole_mul _ (h _ _ _), mul_comm]

theorem IsGauge.part_zero (h : IsGauge (X 0) u g) (hb : b < 0) : part a b g = 0 := by
  ext i k d
  obtain ⟨m, f, h⟩ := h.mem i k d
  rw [coeff_part, laurent_eq m 0 f (by simpa using h), intCoeff_of_neg (by omega)]; rfl

theorem IsGauge.part_one (h : IsGauge (X 1) u g) (ha : a < 0) : part a b g = 0 := by
  ext i k d
  obtain ⟨m, f, h⟩ := h.mem i k d
  rw [coeff_part, laurent_eq 0 m f (by simpa using h), intCoeff_of_neg (by omega)]; rfl

theorem IsGauge.constantCoeff_part {f : Plane p} (h : IsGauge f u g) :
    (part 0 0 g).map constantCoeff = u.map constantCoeff :=
  Matrix.ext fun i k => (congrArg (laurent 0 0) (congrFun₂ h.const i k)).trans (laurent_algebraMap _)

theorem Vanishes.part (h : Vanishes j M) (a b : ℤ) : Vanishes j (part a b M) :=
  vanishes_iff.2 fun i k d hd => by rw [coeff_part, vanishes_iff.1 h i k d hd, laurent_zero]

theorem vanishes_of_parts (hM : M ∈ overlap p n)
    (h : ∀ a b, (∀ a' b', a' + b' < a + b → Vanishes j (part a' b' M)) → Vanishes j (part a b M)) :
    Vanishes j M := by
  have : ∀ᶠ m : ℤ in Filter.atBot, ∀ i k, ∀ d ∈ {d : Index n →₀ ℕ | d.degree < j}, ∀ a b, a + b < m →
      laurent a b (coeff d (M i k)) = 0 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k =>
      (Finsupp.finite_of_degree_lt j).eventually_all.2 fun d _ => ?_
    obtain ⟨l, f, e⟩ := exists_monomial_mul_eq (hM i k d)
    filter_upwards [Filter.eventually_le_atBot (-2 * l : ℤ)] with m hm a b hab
    rw [laurent_eq _ _ _ e, intCoeff_of_neg (by omega)]
  obtain ⟨m, hm⟩ := this.exists
  have all (l : ℕ) : ∀ a b, a + b < m + l → Vanishes j (part a b M) := by
    induction l with
    | zero => exact fun a b hab => vanishes_iff.2 fun i k d hd => hm i k d hd a b (by omega)
    | succ l ih => exact fun a b hab => h a b fun a' b' h => ih a' b' (by omega)
  exact vanishes_iff.2 fun i k d hd => eq_zero_of_laurent (hM i k d) fun a b =>
    vanishes_iff.1 (all (a + b - m + 1).toNat a b (by omega)) i k d hd

theorem IsGauge.part_mul {f : Plane p} (h : IsGauge f u g) (hM : M ∈ overlap p n) (hj : Vanishes j M)
    (low : ∀ a' b', a' + b' < a + b → Vanishes (j + 1) (part a' b' M)) :
    Vanishes (j + 1) (part a b (M * g) - part a b M * part 0 0 g) ∧
      Vanishes (j + 1) (part a b (g * M) - part 0 0 g * part a b M) := by
  rw [Bundle.mem_overlap] at hM
  have c (i k) : constantCoeff (g i k) = algebraMap _ _ (u i k) := congrFun₂ h.const i k
  have c' (i k) : constantCoeff (part 0 0 g i k) = constantCoeff (u i k) :=
    congrFun₂ h.constantCoeff_part i k
  constructor
  all_goals
    refine vanishes_sub_iff.2 fun i k d hd => ?_
    simp only [coeff_part, Matrix.mul_apply, map_sum, mul_comm (g _ _), mul_comm (part 0 0 g _ _),
      coeff_mul_of_mem_orderIdeal (hj _ _) _ hd, coeff_mul_of_mem_orderIdeal (hj.part a b _ _) _ hd, c, c']
    rw [laurent_sum _ fun _ => mul_mem (hM _ _ _) (Subalgebra.algebraMap_mem _ _)]
    exact Finset.sum_congr rfl fun l _ =>
      laurent_mul_algebraMap (hM _ _ _) (fun a' b' lt => vanishes_iff.1 (low a' b' lt) _ _ d hd) _

def substitute (s : Index n → Transverse p n) (M : Matrix (Index n) (Index n) (Ambient p n)) :
    Matrix (Index n) (Index n) (Ambient p n) :=
  M.map (subst fun j => (map (algebraMap ℤ_[p] (PlaneField p)) (s j) : Ambient p n))

theorem exists_coeff_substitute (hs : ∀ i, constantCoeff (s i) = 0) (e : Index n →₀ ℕ) :
    ∃ (t : Finset (Index n →₀ ℕ)) (c : (Index n →₀ ℕ) → ℤ_[p]),
      (∀ F : Transverse p n, coeff e (subst s F) = ∑ d ∈ t, c d * coeff d F) ∧
      ∀ M i k, coeff e (substitute s M i k) = ∑ d ∈ t, c d • coeff d (M i k) := by
  have h := hasSubst_of_constantCoeff_zero hs
  let c (d : Index n →₀ ℕ) := coeff e (d.prod fun i m => s i ^ m)
  have fin : c.support.Finite :=
    Set.Finite.subset (coeff_subst_finite (R := ℤ_[p]) h (fun _ => 1) e) fun d hd z =>
      hd ((one_smul ℤ_[p] _).symm.trans z)
  refine ⟨fin.toFinset, c, fun F => ?_, fun M i k => ?_⟩
  · rw [coeff_subst h, ← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun _ => mul_comm _ _
    · exact fun d hd => fin.mem_toFinset.2 (left_ne_zero_of_mul hd)
  · rw [substitute, Matrix.map_apply, coeff_subst (hasSubst_of_constantCoeff_zero (by simp [hs])),
      ← finsum_eq_sum_of_support_subset]
    · refine finsum_congr fun d => ?_
      simp only [← map_pow, ← map_finsuppProd, coeff_map]
      rw [smul_eq_mul, Algebra.smul_def, mul_comm]
    · exact fun d hd => fin.mem_toFinset.2 (left_ne_zero_of_smul hd)

theorem substitute_mem (hs : ∀ i, constantCoeff (s i) = 0) (h : M ∈ overlap p n) :
    substitute s M ∈ overlap p n := mem_overlap.2 fun i k e => by
  obtain ⟨t, c, -, hc⟩ := exists_coeff_substitute hs e
  exact hc M i k ▸ sum_mem fun d _ => smul_mem_away _ (h i k d)

theorem part_substitute (hs : ∀ i, constantCoeff (s i) = 0) (h : M ∈ overlap p n) :
    part a b (substitute s M) = (part a b M).map (subst s) := by
  ext i k e
  obtain ⟨t, c, hc, hc'⟩ := exists_coeff_substitute hs e
  rw [coeff_part, hc', Matrix.map_apply, hc, laurent_sum _ fun d => smul_mem_away _ (h i k d)]
  exact Finset.sum_congr rfl fun d _ => laurent_smul _ (h i k d)

theorem substitute_one_add_pole_add (hs : ∀ i, constantCoeff (s i) = 0) :
    substitute s (1 + pole μ + M) = 1 + pole (μ.map (subst s)) + substitute s M := by
  have h : HasSubst fun j => (map (algebraMap ℤ_[p] (PlaneField p)) (s j) : Ambient p n) :=
    hasSubst_of_constantCoeff_zero (by simp [hs])
  have hom (M) : substitute s M = (substAlgHom (R := PlaneField p) h).mapMatrix M := by
    rw [AlgHom.mapMatrix_apply, coe_substAlgHom]; rfl
  have : substitute s (pole μ) = pole (μ.map (subst s)) := by
    ext i k e
    obtain ⟨t, c, hc, hc'⟩ := exists_coeff_substitute hs e
    simp only [hc', coeff_pole, Matrix.map_apply, hc, simplePole, Finset.sum_smul, mul_smul]
  rw [← this, hom, hom, hom, map_add, map_add, map_one]

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
