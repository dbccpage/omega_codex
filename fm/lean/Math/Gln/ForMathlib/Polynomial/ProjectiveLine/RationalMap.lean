import Gln.ForMathlib.Polynomial.ProjectiveLine.JetMatrix

open Polynomial OnePoint
open MvPolynomial (bind₁ isHomogeneous_X_pow isHomogeneous_C_mul_X)

namespace ParabolicBundle

variable {K : Type} [Field K]

variable (K) in
structure RationalMap where
  toFun : OnePoint K → OnePoint K
  degree : ℕ
  degree_pos : 0 < degree
  coord : Fin 2 → K[X,Y]
  isHomogeneous (i) : (coord i).IsHomogeneous degree
  exists_valueAt_coord (s) : ∃ c ≠ 0, ∀ i, valueAt s (coord i) = c * valueAt (toFun s) (.X i)

namespace RationalMap

variable (φ : RationalMap K)

instance : CoeFun (RationalMap K) fun _ => OnePoint K → OnePoint K := ⟨toFun⟩

noncomputable def substitutionMatrix (e : ℕ) : Matrix (Fin (φ.degree * (e - 1) + 1)) (Fin e) K :=
  formMatrix (bind₁ φ.coord).toLinearMap e _

noncomputable def multiplicity (s b : OnePoint K) : ℕ∞ :=
  emultiplicity X (localExpansion s (bind₁ φ.coord (localParameter b)))

theorem isSection_bind₁ {e : ℕ} (F : K[X,Y]) (hF : IsSection e F) :
    IsSection (φ.degree * (e - 1) + 1) (bind₁ φ.coord F) := by
  obtain ⟨n, rfl, hF⟩ := hF
  exact ⟨_, rfl, hF.aeval _ φ.isHomogeneous⟩

variable {φ} {m : ℕ} {s b : OnePoint K}

variable (φ s) in
theorem exists_valueAt_bind₁ : ∃ c ≠ (0 : K), ∀ {n} {F : K[X,Y]}, F.IsHomogeneous n →
    valueAt s (bind₁ φ.coord F) = c ^ n * valueAt (φ s) F := by
  obtain ⟨c, ne, eq⟩ := φ.exists_valueAt_coord s
  let v (i) := valueAt (φ s) (.X i)
  refine ⟨c, ne, fun {n F} hF => ?_⟩
  calc valueAt s (bind₁ φ.coord F) = F.aeval (c • v) := by
        rw [bind₁, MvPolynomial.comp_aeval_apply, funext eq]
        rfl
    _ = c ^ n * F.aeval v := hF.aeval_smul_eq_pow_mul c v
    _ = c ^ n * valueAt (φ s) F := by
        rw [MvPolynomial.aeval_unique (valueAt (φ s))]
        rfl

theorem le_multiplicity_iff :
    m ≤ φ.multiplicity s b ↔ X ^ m ∣ localExpansion s (bind₁ φ.coord (localParameter b)) :=
  pow_dvd_iff_le_emultiplicity.symm

theorem apply_eq_iff_one_le_multiplicity : φ s = b ↔ 1 ≤ φ.multiplicity s b := by
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  rw [← Nat.cast_one, le_multiplicity_iff, pow_one, X_dvd_iff, ← valueAt_apply,
    value (isHomogeneous_localParameter b)]
  simp [ne]

theorem apply_eq_of_le_multiplicity (hm : m ≠ 0) (le : m ≤ φ.multiplicity s b) : φ s = b :=
  apply_eq_iff_one_le_multiplicity.2 (le.trans' (mod_cast hm.pos))

variable (φ)

structure HasFibres {ι κ : Type} [Fintype ι] [Fintype κ] (ν' : κ → OnePoint K) (ν : ι → OnePoint K)
    (j : κ → ι) (m : κ → ℕ) : Prop where
  eventually_notMem : ∀ᶠ s in Filter.cofinite, φ s ∉ Set.range ν
  pos (w) : 0 < m w
  le_multiplicity (w) : m w ≤ φ.multiplicity (ν' w) (ν (j w))
  sum_eq (r : ι → ℝ) : ∑ w, m w * r (j w) = φ.degree * ∑ v, r v

variable {ι : Type} [Fintype ι] {ν' ν : ι → OnePoint K}

variable {φ} in
theorem hasFibres_of_injective (injective : Function.Injective φ)
    (ramified : ∀ s, φ.degree ≤ φ.multiplicity s (φ s)) (hν : ∀ v, φ (ν' v) = ν v) :
    φ.HasFibres ν' ν id fun _ => φ.degree where
  eventually_notMem :=
    injective.tendsto_cofinite.eventually (Set.finite_range ν).eventually_cofinite_notMem
  pos _ := φ.degree_pos
  le_multiplicity v := hν v ▸ ramified (ν' v)
  sum_eq := by simp [Finset.mul_sum]

theorem evalMatrix_mul_substitutionMatrix (s : OnePoint K) (e : ℕ) :
    ∃ c ≠ (0 : K), evalMatrix s (φ.degree * (e - 1) + 1) * φ.substitutionMatrix e =
      c • evalMatrix (φ s) e := by
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  have entry (i : Fin e) : valueAt s (bind₁ φ.coord (monomials e i)) =
      c ^ (e - 1) * valueAt (φ s) (monomials e i) := by
    obtain ⟨_, rfl, form⟩ := isSection_monomials (A := K) i
    exact value form
  exact ⟨c ^ (e - 1), pow_ne_zero _ ne,
    (formRows_mul_formMatrix _ φ.isSection_bind₁).trans (Matrix.ext fun _ => entry)⟩

theorem exists_eq_mul_valueAt {v : Fin 2 → K} (ne : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    ∃ a : OnePoint K, ∃ c ≠ 0, ∀ i, v i = c * valueAt a (.X i) := by
  obtain zero | y_ne := eq_or_ne (v 1) 0
  · exact ⟨∞, v 0, by simpa [zero] using ne⟩
  · exact ⟨(v 0 / v 1 : K), v 1, y_ne, by simp [mul_div_cancel₀, y_ne]⟩

theorem exists_of_isCoprime {N D : K[X]} (coprime : IsCoprime N D) (pos : 0 < m)
    (le : D.natDegree + m ≤ N.natDegree) : ∃ φ : RationalMap K, φ.degree = N.natDegree ∧
      m ≤ φ.multiplicity ∞ ∞ ∧ ∀ (c b : K) (k : ℕ), k ≤ φ.multiplicity c b ↔
        (X - C c) ^ k ∣ N - b • D := by
  obtain ⟨d, degree⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right le)
  let num := N.homogenize (d + m)
  let den := D.homogenize d * .X 1 ^ m
  let G := ![num, den]
  have num_finite (c : K) : localExpansion (.some c) num = N.comp (X + C c) := by
    rw [localExpansion_coe, aeval_homogenize_of_eq_one degree.le _ rfl]
    rfl
  have den_finite (c : K) : localExpansion (.some c) den = D.comp (X + C c) := by
    rw [localExpansion_coe, map_mul, aeval_homogenize_of_eq_one (by omega) _ rfl]
    simp [comp_eq_aeval]
  have leading : valueAt ∞ num = N.leadingCoeff := by
    simp only [num]
    rw [homogenize, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, ← degree]
  have apart : ∀ s, valueAt s num ≠ 0 ∨ valueAt s den ≠ 0
    | ∞ => .inl <| leading ▸ leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega))
    | .some c => by
      have values : N.eval c ≠ 0 ∨ D.eval c ≠ 0 := aeval_ne_zero_of_isCoprime coprime c
      simpa only [valueAt_apply, num_finite, den_finite, ← taylor_apply, taylor_coeff_zero]
  choose f hf using fun s => exists_eq_mul_valueAt (v := (valueAt s <| G ·)) (apart s)
  let φ : RationalMap K :=
    { toFun := f
      degree := d + m
      degree_pos := by omega
      coord := G
      isHomogeneous := Fin.forall_fin_two.2
        ⟨isHomogeneous_homogenize N, (isHomogeneous_homogenize D).mul (isHomogeneous_X_pow ..)⟩
      exists_valueAt_coord := hf }
  have pole : X ^ m ∣ localExpansion ∞ (bind₁ G (localParameter ∞)) :=
    calc X ^ m
      _ ∣ localExpansion ∞ (D.homogenize d) * X ^ m := dvd_mul_left ..
      _ = localExpansion ∞ den := by simp [den]
      _ = _ := by simp [localParameter, evalLocalParameter, G]
  have fibre (c b : K) :
      localExpansion (.some c) (bind₁ G (localParameter b)) = (N - b • D).comp (X + C c) :=
    calc _ = localExpansion (.some c) (num - b • den) := by
          simp [localParameter, evalLocalParameter, G]
      _ = _ := by rw [map_sub, _root_.map_smul, num_finite, den_finite, sub_comp, smul_comp]
  exact ⟨φ, degree.symm, le_multiplicity_iff.2 pole, fun c b k => by
    rw [le_multiplicity_iff, fibre, X_sub_C_pow_dvd_iff]⟩

variable (K) in
@[simps degree] noncomputable def pow (k : ℕ) [NeZero k] : RationalMap K where
  toFun := .map (· ^ k)
  degree := k
  degree_pos := NeZero.pos k
  coord i := .X i ^ k
  isHomogeneous _ := isHomogeneous_X_pow ..
  exists_valueAt_coord s := ⟨1, one_ne_zero, by cases s <;> simp [NeZero.ne k]⟩

theorem pow_apply (k : ℕ) [NeZero k] (s : OnePoint K) : pow K k s = s.map (· ^ k) := rfl

theorem le_multiplicity_pow_char (p f : ℕ) [ExpChar K p] [NeZero p] (s : OnePoint K) :
    (p ^ f : ℕ) ≤ (pow K (p ^ f)).multiplicity s (s.map (· ^ p ^ f)) := by
  rw [le_multiplicity_iff]
  cases s <;> simp [localParameter, evalLocalParameter, pow, smul_eq_C_mul, add_pow_expChar_pow]

theorem hasFibres_pow_char {p f : ℕ} [ExpChar K p] [NeZero p]
    (hν : ∀ v, (ν' v).map (· ^ p ^ f) = ν v) :
    (pow K (p ^ f)).HasFibres ν' ν id fun _ => p ^ f :=
  hasFibres_of_injective (Option.map_injective (iterateFrobenius_inj K p f))
    (le_multiplicity_pow_char p f) hν

variable [DecidableEq K] (γ : GL (Fin 2) K)

noncomputable def mobius : RationalMap K where
  toFun := (γ • ·)
  degree := 1
  degree_pos := one_pos
  coord i := .C (γ i 0) * .X 0 + .C (γ i 1) * .X 1
  isHomogeneous := by simp [isHomogeneous_C_mul_X, MvPolynomial.IsHomogeneous.add]
  exists_valueAt_coord s := by
    have det := Matrix.det_fin_two γ.1 ▸ γ.det_ne_zero
    cases s <;> simp [smul_infty_eq_ite, smul_some_eq_ite] <;> split_ifs <;> simp <;> grind

theorem hasFibres_mobius (hν : ∀ v, γ • ν' v = ν v) : (mobius γ).HasFibres ν' ν id 1 :=
  hasFibres_of_injective (MulAction.injective γ)
    (fun _ => apply_eq_iff_one_le_multiplicity.1 rfl) hν

end RationalMap

end ParabolicBundle
