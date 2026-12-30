import Gln.ForMathlib.Birational.Filtration
import Gln.ForMathlib.Elimination.Variety.Noether
import Gln.ForMathlib.Field.LinearDisjointness.RegularExtension
import Gln.ForMathlib.Field.Transcendence.Basis
import Gln.ForMathlib.Valuation.Discrete.Order
import Gln.ForMathlib.Valuation.Gauss.Family
later_mathlib

open Filter IntermediateField MvPolynomial Module Set Submodule

namespace FunctionField

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K] {x : σ → K} {y : τ → K} {a : K} {m : ℕ}

variable (k x m) in
def polesLE : Submodule k K where
  carrier := {a
    | ∀ O : ValuationSubring K, O.IsOver k → ∀ γ ∈ O, (∀ i, γ * x i ∈ O) → γ ^ m * a ∈ O}
  zero_mem' := by simp
  add_mem' ha hb O hO γ hγ cancels :=
    mul_add (γ ^ m) .. ▸ add_mem (ha O hO γ hγ cancels) (hb O hO γ hγ cancels)
  smul_mem' c _ ha O hO γ hγ cancels :=
    mul_smul_comm c (γ ^ m) _ ▸ hO.toSubalgebra.smul_mem (ha O hO γ hγ cancels) c

theorem isAlgebraFiltration_polesLE : IsAlgebraFiltration (polesLE k x) where
  one_le m := one_le.2 fun _ _ _ hγ _ ↦ by simpa using pow_mem hγ m
  mul_le _ _ := mul_le.2 fun _ ha _ hb O hO γ hγ cancels ↦ by
    simpa only [pow_add, mul_mul_mul_comm] using
      mul_mem (ha O hO γ hγ cancels) (hb O hO γ hγ cancels)

theorem pow_mem_polesLE (i : σ) : x i ^ m ∈ polesLE k x m :=
  fun _ _ γ _ cancels ↦ mul_pow γ .. ▸ pow_mem (cancels i) m

theorem pow_mul_mem_polesLE {g : K} {e : ℕ} (hg : g ∈ polesLE k x e)
    (clears : ∀ i, g * y i ∈ polesLE k x e) (ha : a ∈ polesLE k y m) :
    g ^ m * a ∈ polesLE k x (e * m) := fun O hO γ hγ cancels ↦ by
  have on_y (i) : γ ^ e * g * y i ∈ O := mul_assoc _ g _ ▸ clears i O hO γ hγ cancels
  simpa only [mul_pow, pow_mul, mul_assoc] using ha O hO _ (hg O hO γ hγ cancels) on_y

theorem mem_polesLE_of_forall_valuation_le
    (h : ∀ O : ValuationSubring K, O.IsOver k → ∃ g ∈ polesLE k x m,
      O.valuation a ≤ O.valuation g) :
    a ∈ polesLE k x m := fun O hO γ hγ cancels ↦ by
  obtain ⟨g, hg, le⟩ := h O hO
  grw [← O.valuation_le_one_iff, map_mul, le, ← map_mul,
    O.valuation_le_one ⟨_, hg O hO γ hγ cancels⟩]

omit [Field k] [Algebra k K] in
theorem valuation_le_pow_of_poles_le [Finite σ] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (ha : ∀ β ∈ v.valuationSubring, (∀ i, β * x i ∈ v.valuationSubring) →
      β ^ m * a ∈ v.valuationSubring) {γ : Γ} (hγ : 1 ≤ γ) (le : ∀ i, v (x i) ≤ γ) :
    v a ≤ γ ^ m := by
  obtain ⟨o, largest⟩ := Finite.exists_max fun o : Option σ ↦ v (o.elim 1 x)
  set c := o.elim 1 x
  have pos : 0 < v c := (largest none).trans_lt' (by simp)
  have cancels (o : Option σ) : c⁻¹ * o.elim 1 x ∈ v.valuationSubring := by
    simpa [inv_mul_le_iff₀ pos] using largest o
  have regular : c⁻¹ ^ m * a ∈ v.valuationSubring :=
    ha _ (by simpa using cancels none) (cancels <| some ·)
  calc v a ≤ v c ^ m := by simpa [inv_mul_le_iff₀, pos] using regular
    _ ≤ γ ^ m := pow_le_pow_left' (by cases o <;> simp [c, hγ, le]) m

theorem leadingCoeff_mul_mem_polesLE {R : Type*} [CommRing R] [Algebra R K] {p : Polynomial R}
    (mem : ∀ i, algebraMap R K (p.coeff i) ∈ polesLE k x m) (root : p.aeval a = 0) :
    algebraMap R K p.leadingCoeff * a ∈ polesLE k x m :=
  mem_polesLE_of_forall_valuation_le fun O _ ↦ by
  obtain ⟨_, ⟨i, rfl⟩, largest⟩ :=
    exists_max_image _ (O.valuation <| algebraMap R K ·) p.finite_range_coeff (range_nonempty _)
  exact ⟨_, mem
    i, by simpa using O.valuation.map_leadingCoeff_mul_root_le (fun j ↦ largest _ ⟨j, rfl⟩) root⟩

theorem eventually_mem_polesLE (ha : a ∈ Algebra.adjoin k (range x)) :
    ∀ᶠ e in atTop, a ∈ polesLE k x e :=
  isAlgebraFiltration_polesLE.eventually_mem <| Algebra.adjoin_mono
    (range_subset_iff.2 fun i ↦ mem_iUnion.2 ⟨1, by simpa using pow_mem_polesLE (m := 1) i⟩) ha

theorem exists_mul_mem_polesLE [Fintype τ]
    (hy : ∀ b, IsAlgebraic (Algebra.adjoin k (range x)) (y b)) :
    ∃ g ∈ Algebra.adjoin k (range x), g ≠ 0 ∧ ∃ e : ℕ, g ∈ polesLE k x e ∧
      ∀ b, g * y b ∈ polesLE k x e := by
  choose r ne root using hy
  let p := ∏ b, r b
  have p_root (b) : p.aeval (y b) = 0 :=
    (map_prod ..).trans (Finset.prod_eq_zero (Finset.mem_univ b) (root b))
  have levels : ∀ᶠ e in atTop, ∀ c ∈ range p.coeff, ↑c ∈ polesLE k x e :=
    p.finite_range_coeff.eventually_all.2 fun c _ ↦ eventually_mem_polesLE c.2
  obtain ⟨e, mem⟩ : ∃ e, ∀ i, ↑(p.coeff i) ∈ polesLE k x e := by simpa using levels.exists
  have leading_ne : (p.leadingCoeff : K) ≠ 0 := by simpa [p, Finset.prod_eq_zero_iff] using ne
  exact ⟨_, p.leadingCoeff.2, leading_ne, e, mem _,
    fun b ↦ leadingCoeff_mul_mem_polesLE mem (p_root b)⟩

theorem exists_forall_pow_mul_aeval_mul_mem {F : Type*} [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] {t : σ → F} (ht : IsTranscendenceBasis k t) (hx : x = algebraMap F K ∘ t)
    {O : ValuationSubring K} [IsDiscreteValuationRing O] (hO : O.IsOver k) {γ : K} (hγ : γ ∈ O)
    (cancels : ∀ i, γ * x i ∈ O) (ha : O.IsOver F → a ∈ O) :
    ∃ P ≠ (0 : MvPolynomial σ k), ∀ Q, ∃ e : ℕ, γ ^ e * (aeval x (P * Q) * a) ∈ O := by
  have range_eq := Algebra.adjoin_range_eq_range_aeval k x
  suffices ∃ P ≠ (0 : MvPolynomial σ k), ∃ e : ℕ, γ ^ e * (aeval x P * a) ∈ O by
    obtain ⟨P, ne, e, mem⟩ := this
    refine ⟨P, ne, fun Q ↦ ?_⟩
    obtain ⟨n, poles : aeval x Q ∈ polesLE k x n⟩ :=
      (eventually_mem_polesLE (range_eq.ge ⟨Q, rfl⟩)).exists
    exact ⟨e + n, mem_of_eq_of_mem (by rw [map_mul]; ring) (mul_mem mem (poles O hO γ hγ cancels))⟩
  by_cases base : O.IsOver F
  · exact ⟨1, one_ne_zero, 0, by simpa using ha base⟩
  obtain ⟨s, pole⟩ := not_forall.1 base
  have ne : algebraMap F K s ≠ 0 := ne_of_mem_of_not_mem O.zero_mem pole |>.symm
  obtain ⟨j, cleared⟩ := exists_pow_mul_mem (O.inv_mem_nonunits_iff.2 (.inr pole)) a
  obtain ⟨g, polynomial, g_ne, e, -, poles⟩ := exists_mul_mem_polesLE fun _ : Unit ↦
    ht.isAlgebraic_apply (IsScalarTower.toAlgHom k F K) (Algebra.adjoin k (range x))
      (fun i ↦ Algebra.subset_adjoin ⟨i, congrFun hx i⟩) (s ^ j)
  obtain ⟨P, rfl : aeval x P = g⟩ := range_eq.le polynomial
  refine ⟨P, fun zero ↦ g_ne (by simp [zero]), e, ?_⟩
  convert mul_mem (poles () O hO γ hγ cancels) cleared using 1
  simp [ne, mul_assoc]

theorem trace_mem_polesLE {F : IntermediateField k K} [FiniteDimensional F K] {ξ : σ → F}
    (ha : a ∈ polesLE k
      (ξ · : σ → K) m) : Algebra.trace F K a ∈ polesLE k ξ m := fun O hO γ hγ cancels ↦ by
  have integral : IsIntegral O (γ ^ m • a) := isIntegral_iff_forall_mem_valuationSubring.2
    fun V hV ↦ ha V (hV ⟨_, hO ·⟩) γ (hV ⟨γ, hγ⟩) fun j ↦ hV ⟨γ * ξ j, cancels j⟩
  simpa using O.map_mem_of_isIntegral (.id F) (·.2) (Algebra.isIntegral_trace (L := F) integral)

open scoped NNReal in
theorem exists_aeval_eq_of_mem_polesLE [Finite σ] (hx : AlgebraicIndependent k x)
    (top : adjoin k (range x) = ⊤)
    (ha : a ∈ polesLE k x m) : ∃ P : MvPolynomial σ k, P.totalDegree ≤ m ∧ aeval x P = a := by
  classical
  let A := Algebra.adjoin k (range x)
  have : IsFractionRing A K := A.isFractionRing_of_adjoin_eq_top top Algebra.subset_adjoin
  have : IsIntegrallyClosed A := .of_equiv hx.aevalEquiv.toRingEquiv
  have integral : IsIntegral A a :=
    isIntegral_adjoin_iff_forall_valuationSubring.2 fun O hO subset ↦ by
    simpa using ha O hO 1 O.one_mem fun j ↦ by simpa using subset ⟨j, rfl⟩
  obtain ⟨⟨_, mem⟩, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 integral
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k x).le mem
  refine ⟨P, Finset.sup_le fun d hd ↦ ?_, rfl⟩
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty σ
  · simp [Subsingleton.elim d 0]
  let u : Valuation k ℝ≥0 := 1
  obtain ⟨O, hO : ∀ P Q, O.valuation (aeval x P) ≤ O.valuation (aeval x Q) ↔
      u.weightedGauss 2 P ≤ u.weightedGauss 2 Q⟩ :=
    hx.exists_valuationSubring_weightedGauss u fun _ ↦ two_ne_zero
  have constants : O.valuation.valuationSubring.IsOver k := fun c ↦ by
    simpa [u, O.valuation_le_one_iff, Valuation.one_apply_le_one] using hO (C c) 1
  have one_le : 1 ≤ O.valuation (x i) := by simpa using hO 1 (X i)
  have largest (j) : O.valuation (x j) ≤ O.valuation (x i) := by simpa using hO (X j) (X i)
  have le : O.valuation (aeval x P) ≤ O.valuation (aeval x (X i ^ m : MvPolynomial σ k)) := by
    simpa using valuation_le_pow_of_poles_le O.valuation (ha _ constants) one_le largest
  rw [← pow_le_pow_iff_right₀ (one_lt_two (α := ℝ≥0))]
  calc 2 ^ ∑ j ∈ d.support, d j = u (P.coeff d) * d.prod fun _ (n : ℕ) ↦ (2 : ℝ≥0) ^ n := by
        simp [u, Valuation.one_apply_of_ne_zero (mem_support_iff.1 hd), Finsupp.prod,
          Finset.prod_pow_eq_pow_sum]
    _ ≤ u.weightedGauss 2 P := (u.isGreatest_weightedGauss 2 P).2 ⟨d, rfl⟩
    _ ≤ u.weightedGauss 2 (X i ^ m) := (hO ..).1 le
    _ = 2 ^ m := by simp

theorem _root_.IsTranscendenceBasis.exists_aeval_eq_trace [Finite σ]
    (hx : IsTranscendenceBasis k x) [FiniteDimensional (adjoin k (range x)) K]
    (ha : a ∈ polesLE k x m) : ∃ P : MvPolynomial σ k, P.totalDegree ≤ m ∧
      aeval x P = Algebra.trace (adjoin k (range x)) K a := by
  let ξ (i) : adjoin k (range x) := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  obtain ⟨P, degree, trace⟩ := exists_aeval_eq_of_mem_polesLE (hx.1.of_comp (x := ξ) (val _))
    (adjoin_range_coord_eq_top k x) (trace_mem_polesLE (ξ := ξ) ha)
  exact ⟨P, degree, (comp_aeval_apply ξ (val _) P).symm.trans (congrArg Subtype.val trace)⟩

variable [Fintype τ] [CharZero k]

omit [Fintype τ] in
theorem finrank_polesLE_le [Fintype σ] (hx : IsTranscendenceBasis k x) {c d e : ℕ}
    {b : Basis (Fin d) (adjoin k (range x)) K} (hb : ∀ i, b i ∈ polesLE k y c) {g : K} (ne : g ≠ 0)
    (hg : g ∈ polesLE k x e) (clears : ∀ i, g * y i ∈ polesLE k x e) (m : ℕ) :
    Module.Finite k (polesLE k y m) ∧ finrank k (polesLE k y m) ≤
      d * (e * (c + 1) + 1) ^ Fintype.card σ * (m + 1) ^ Fintype.card σ := by
  have := b.finiteDimensional_of_finite
  let G := g ^ (m + c)
  have cleared {a} (ha : a ∈ polesLE k y m) (i) : G * (a * b i) ∈ polesLE k x (e * (m + c)) :=
    pow_mul_mem_polesLE hg clears (isAlgebraFiltration_polesLE.mul_mem ha (hb i))
  let V := restrictTotalDegree σ k (e * (m + c))
  let Φ : (Fin d → V) →ₗ[k] K :=
    { toFun P := (∑ i, aeval x (P i).1 * b.traceDual i) / G
      map_add' := by simp [add_mul, add_div, Finset.sum_add_distrib]
      map_smul' := by simp [smul_div_assoc, ← Finset.smul_sum] }
  have le : polesLE k y m ≤ Φ.range := fun a ha ↦ by
    choose P degree trace using fun i ↦ hx.exists_aeval_eq_trace (cleared ha i)
    have expansion : ∑ i, aeval x (P i) * b.traceDual i = G * a := by
      simpa [trace, Algebra.smul_def, mul_assoc] using b.traceDual.sum_repr (G * a)
    exact ⟨fun i ↦ ⟨P i, (mem_restrictTotalDegree ..).2 (degree i)⟩, by simp [Φ, expansion, G, ne]⟩
  have degree : e * (m + c) + 1 ≤ (e * (c + 1) + 1) * (m + 1) := by
    nlinarith [(e * c * m).zero_le]
  refine ⟨finiteDimensional_of_le le, ?_⟩
  calc finrank k (polesLE k y m) ≤ finrank k (Fin d → V) :=
        (Submodule.finrank_mono le).trans Φ.finrank_range_le
    _ = d * (e * (m + c) + Fintype.card σ).choose (Fintype.card σ) := by
        simp [V, finrank_pi_fintype, finrank_restrictTotalDegree]
    _ ≤ _ := by grw [Nat.choose_add_le_add_one_pow, degree, mul_pow, mul_assoc]

variable [Algebra.EssFiniteType k K]

variable (y) in
theorem exists_finrank_polesLE_le [Fintype σ] (hx : IsTranscendenceBasis k x) :
    ∃ C : ℕ, ∀ m, Module.Finite k (polesLE k y m) ∧
      finrank k (polesLE k y m) ≤ C * (m + 1) ^ Fintype.card σ := by
  have := hx.finiteDimensional_adjoin
  let b := finBasis (adjoin k (range x)) K
  obtain ⟨g, -, ne, e, hg, clears⟩ :=
    exists_mul_mem_polesLE (y := Sum.elim y b) fun _ ↦ hx.isAlgebraic.isAlgebraic _
  have hb (i) : b i ∈ polesLE k (Sum.elim y b) 1 := fun _ _ _ _ cancels ↦ by
    simpa using cancels (.inr i)
  have le (m) : polesLE k y m ≤ polesLE k (Sum.elim y b) m :=
    fun _ ha O hO γ hγ cancels ↦ ha O hO γ hγ (cancels <| .inl ·)
  exact ⟨_, fun m ↦ have ⟨_, bound⟩ := finrank_polesLE_le hx hb ne hg clears m
    ⟨finiteDimensional_of_le (le m), (Submodule.finrank_mono (le m)).trans bound⟩⟩

omit [Algebra.EssFiniteType k K] [CharZero k] in
theorem linearIndependent_mul_pow {ι : Type*} {w : ι → K} (independent : LinearIndependent k w)
    {g : K} (ne : g ≠ 0) (transcendental : Transcendental (Algebra.adjoin k (range (w · / g))) a) :
    LinearIndependent k fun p : ι × ℕ ↦ w p.1 * a ^ p.2 := by
  let L := Algebra.adjoin k (range (w · / g))
  have ratios : LinearIndependent k fun l ↦ (⟨w l / g, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : L) :=
    .of_comp (.mulRight k g ∘ₗ L.val.toLinearMap) (by simpa [Function.comp_def, ne])
  have powers : LinearIndependent L fun j : ℕ ↦ a ^ j :=
    transcendental_iff_linearIndependent_pow.1 transcendental
  refine .of_comp (.mulRight k g⁻¹) ?_
  simpa [Function.comp_def, div_eq_mul_inv, mul_right_comm, Algebra.smul_def] using
    linearIndependent_smul ratios powers

theorem exists_algebraicIndependent_div {n : ℕ} {b : τ → K} {e : Fin n → τ}
    (basis : IsTranscendenceBasis k (b ∘ e)) {W : ℕ → Set K} (hW : ∀ m : ℕ, W m ⊆ polesLE k b m)
    {c : ℝ} (hc : 0 < c)
    (big : ∃ᶠ m : ℕ in atTop, c * m ^ n ≤ finrank k (span k (W m))) :
    ∃ m, 0 < m ∧ ∃ f : Fin (n + 1) → K, f 0 ≠ 0 ∧ (∀ l, f l ∈ W m) ∧
      AlgebraicIndependent k fun l : Fin n ↦ f l.succ / f 0 := by
  obtain ⟨C, growth⟩ := exists_finrank_polesLE_le b basis
  obtain ⟨N, hN⟩ := exists_nat_gt (C * 3 ^ n / c)
  obtain ⟨m, large, lt_m⟩ := (big.and_eventually (eventually_gt_atTop N)).exists
  have m_pos : 0 < m := lt_m.pos
  let S := polesLE k b (m + m)
  obtain ⟨_, finrank_le⟩ : Module.Finite k S ∧ finrank k S ≤ C * (m + m + 1) ^ n := by
    simpa using growth (m + m)
  set d := finrank k (span k (W m))
  have count : (finrank k S : ℝ) < m * d :=
    calc _ ≤ (C * (3 * m) ^ n : ℝ) := by
          grw [finrank_le, show m + m + 1 ≤ 3 * m by omega]
          norm_cast
      _ = C * 3 ^ n / c * (c * m ^ n) := by simp [field, mul_pow]
      _ < m * (c * m ^ n) := mul_lt_mul_of_pos_right (hN.trans (mod_cast lt_m)) (by positivity)
      _ ≤ m * d := by gcongr
  have d_pos : 0 < d := Nat.cast_pos.1 (large.trans_lt' (by positivity))
  have := Module.finite_of_finrank_pos d_pos
  obtain ⟨w, mem, -, independent⟩ := exists_fun_fin_finrank_span_eq k (W m)
  let g := w ⟨0, d_pos⟩
  have ne : g ≠ 0 := independent.ne_zero _
  have algebraic (i) : IsAlgebraic (Algebra.adjoin k (range (w · / g))) (b i) := by
    by_contra transcendental
    have pow_mem (j : Fin m) : b i ^ j.1 ∈ polesLE k b m :=
      isAlgebraFiltration_polesLE.mono j.2.le (pow_mem_polesLE i)
    let u (p : Fin d × Fin m) : S :=
      ⟨w p.1 * b i ^ (p.2 : ℕ), isAlgebraFiltration_polesLE.mul_mem (hW m (mem _)) (pow_mem _)⟩
    have products : LinearIndependent k u := .of_comp S.subtype <|
      (linearIndependent_mul_pow independent ne transcendental).comp (Prod.map id Fin.val)
        (Function.injective_id.prodMap Fin.val_injective)
    exact count.not_ge (mod_cast by simpa [mul_comm] using products.fintype_card_le_finrank)
  obtain ⟨l, free⟩ := basis.1.exists_comp_of_isAlgebraic fun i ↦ algebraic (e i)
  exact ⟨m, m_pos, Fin.cons g (w ∘ l), ne, Fin.cases (mem _) fun _ ↦ mem _, free⟩

end FunctionField
