import Gln.ForMathlib.Valuation.Discrete.Basic

open Module Function nonZeroDivisors

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

noncomputable def ord (x : K) : ℤ := (v.valuation K).ord x

@[simp] theorem ord_zero : v.ord (0 : K) = 0 := Valuation.ord_zero _

@[simp] theorem ord_one : v.ord (1 : K) = 0 := Valuation.ord_one _

@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := Valuation.ord_neg _ x

@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := Valuation.ord_inv _ x

@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := Valuation.ord_pow _ x n

theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y :=
  Valuation.ord_mul _ hx hy

theorem ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y :=
  Valuation.ord_div _ hx hy

theorem valuation_eq_exp_neg_ord {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-v.ord x) := Valuation.apply_eq_exp_neg_ord _ hx

theorem le_ord_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ v.ord x ↔ v.valuation K x ≤ WithZero.exp (-n) := Valuation.le_ord_iff _ hx

theorem ord_nonneg_iff {x : K} : 0 ≤ v.ord x ↔ v.valuation K x ≤ 1 := Valuation.ord_nonneg_iff _

theorem ord_pos_iff {x : K} (hx : x ≠ 0) : 0 < v.ord x ↔ v.valuation K x < 1 :=
  Valuation.ord_pos_iff _ hx

theorem ord_eq_zero_iff {x : K} (hx : x ≠ 0) : v.ord x = 0 ↔ v.valuation K x = 1 :=
  Valuation.ord_eq_zero_iff _ hx

theorem ord_algebraMap_nonneg (a : R) : 0 ≤ v.ord (algebraMap R K a) :=
  v.ord_nonneg_iff.2 (v.valuation_le_one a)

theorem natCast_le_ord_algebraMap_iff {a : R} (ha : a ≠ 0) {n : ℕ} :
    (n : ℤ) ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal ^ n := by
  rw [v.le_ord_iff (by simpa using ha), valuation_of_algebraMap, intValuation_le_pow_iff_mem]

theorem one_le_ord_algebraMap_iff {a : R} (ha : a ≠ 0) :
    1 ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal := by
  simpa using v.natCast_le_ord_algebraMap_iff (K := K) ha (n := 1)

variable (K) in
theorem exists_ord_eq (n : ℤ) : ∃ x : K, x ≠ 0 ∧ v.ord x = n := by
  obtain ⟨x, hx⟩ := v.valuation_surjective K (WithZero.exp (-n))
  exact ⟨x, (v.valuation K).ne_zero_iff.mp (by simp [hx]), by simp [ord, Valuation.ord, hx]⟩

theorem ord_eq_count {x : K} (hx : x ≠ 0) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hx
  rw [FractionalIdeal.count_well_defined K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (a := b) (J := .span {a}) (by simp [div_eq_inv_mul])]
  simp [ord, Valuation.ord, valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero b), neg_add_eq_sub]

theorem count_le_ord {I : FractionalIdeal R⁰ K} {x : K} (hxI : x ∈ I)
    (hx : x ≠ 0) : FractionalIdeal.count K v I ≤ v.ord x := by
  rw [v.ord_eq_count hx]
  exact FractionalIdeal.count_mono K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (FractionalIdeal.spanSingleton_le_iff_mem.2 hxI)

theorem _root_.FractionalIdeal.mem_iff_forall_count_le_ord
    {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x : K} (hx : x ≠ 0) :
    x ∈ I ↔ ∀ v : HeightOneSpectrum R, FractionalIdeal.count K v I ≤ v.ord x := by
  refine ⟨fun hxI v ↦ v.count_le_ord hxI hx, fun count_le ↦ ?_⟩
  have integral : FractionalIdeal.spanSingleton R⁰ x * I⁻¹ ≤ 1 := by
    refine FractionalIdeal.spanSingleton_mul_le_iff.mpr fun y hyI ↦ ?_
    obtain rfl | hy := eq_or_ne y 0
    · simp
    refine (FractionalIdeal.mem_one_iff _).mpr (mem_integers_of_valuation_le_one K _ fun v ↦ ?_)
    rw [← v.ord_nonneg_iff, v.ord_mul hx hy]
    linarith [count_le v, v.count_le_ord hyI hy, FractionalIdeal.count_inv K v I]
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  simpa [inv_mul_cancel_right₀ hI] using mul_le_mul_left integral I

variable (K) in
theorem _root_.FractionalIdeal.exists_count_eq {n : HeightOneSpectrum R → ℤ}
    (hn : HasFiniteSupport n) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ ∀ v, FractionalIdeal.count K v I = n v :=
  ⟨∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ n v,
    finprod_ne_zero fun v ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
    fun v ↦ FractionalIdeal.count_finprod K v n hn⟩

open FractionalIdeal in
theorem exists_mem_ord_eq_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ x ∈ I, x ≠ 0 ∧ v.ord x = FractionalIdeal.count K v I := by
  classical
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  obtain ⟨x, mem, notMem⟩ : ∃ x ∈ I, x ∉ v.asIdeal * I :=
    SetLike.not_le_iff_exists.1 fun le ↦ by
      simpa [count_mul K v hv hI, count_self] using count_mono K v hI le
  have hx : x ≠ 0 := (ne_of_mem_of_not_mem (FractionalIdeal.zero_mem _) notMem).symm
  obtain ⟨w, lt⟩ : ∃ w, w.ord x < (if v = w then 1 else 0) + count K w I := by
    simpa [mem_iff_forall_count_le_ord (mul_ne_zero hv hI) hx, count_mul K _ hv hI, count_maximal]
      using notMem
  have le : count K w I ≤ w.ord x := w.count_le_ord mem hx
  exact ⟨x, mem, hx, by grind⟩

@[fun_prop]
theorem hasFiniteSupport_ord (x : K) :
    HasFiniteSupport fun v : HeightOneSpectrum R ↦ v.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [HasFiniteSupport]
  · simp only [ord_eq_count _ hx]
    exact FractionalIdeal.finite_factors _

theorem finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite :=
  Set.Finite.subset (hasFiniteSupport_ord x) fun v hv ↦ (v.ord_eq_zero_iff hx).not.mpr hv

variable {n : HeightOneSpectrum R → ℤ} (hn : n.HasFiniteSupport)
include hn

variable (K) in
theorem exists_integer_valuation_sub_le (a : HeightOneSpectrum R → R) :
    ∃ y : R, ∀ v : HeightOneSpectrum R, v.valuation K (algebraMap R K (y - a v)) ≤ .exp (n v) := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ v ∈ hn.toFinset, y - a v ∈ v.asIdeal ^ (-n v).toNat :=
    exists_forall_sub_mem_ideal _ _ (prime := fun v _ ↦ v.prime)
      (coprime := fun _ _ _ _ ↦ mt HeightOneSpectrum.ext) fun v ↦ a v
  refine ⟨y, fun v ↦ ?_⟩
  have congruent : y - a v ∈ v.asIdeal ^ (-n v).toNat := by
    by_cases zero : n v = 0
    · simp [zero]
    · exact hy v (hn.mem_toFinset.2 zero)
  calc _ = v.intValuation (y - a v) := v.valuation_of_algebraMap (y - a v)
    _ ≤ WithZero.exp (-(-n v).toNat : ℤ) := (v.intValuation_le_pow_iff_mem _ _).2 congruent
    _ ≤ WithZero.exp (n v) := WithZero.exp_le_exp.2 (by omega)

theorem exists_valuation_sub_le_of_finite_range {a : HeightOneSpectrum R → K}
    (finite : (Set.range a).Finite) :
    ∃ y : K, ∀ v : HeightOneSpectrum R, v.valuation K (y - a v) ≤ .exp (n v) := by
  obtain ⟨⟨q, hq⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finset R⁰ finite.toFinset
  have multiple (v) : ∃ b : R, algebraMap R K b = algebraMap R K q * a v :=
    Algebra.smul_def q (a v) ▸ integral (a v) (by simp)
  choose b hb using multiple
  replace hq : algebraMap R K q ≠ 0 := by simpa using nonZeroDivisors.ne_zero hq
  obtain ⟨y, near⟩ :=
    exists_integer_valuation_sub_le K (n := fun v ↦ n v - v.ord (algebraMap R K q)) (by fun_prop) b
  refine ⟨algebraMap R K y / algebraMap R K q, fun v ↦ ?_⟩
  rw [div_sub' hq, map_div₀, ← hb, ← map_sub, v.valuation_eq_exp_neg_ord hq,
    div_le_iff₀ WithZero.exp_pos]
  exact near v

end IsDedekindDomain.HeightOneSpectrum
