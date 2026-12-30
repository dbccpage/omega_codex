import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs

open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open scoped IntermediateField

section LUSMvH
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

theorem ringOfIntegers_coe_mul (x y : 𝓞 K) : ((x * y : 𝓞 K) : K) = (x : K) * y := map_mul (algebraMap (𝓞 K) K) x y
theorem ringOfIntegers_coe_pow (x : 𝓞 K) (n : ℕ) : ((x ^ n : 𝓞 K) : K) = (x : K) ^ n := map_pow (algebraMap (𝓞 K) K) x n
theorem ringOfIntegers_coe_add (x y : 𝓞 K) : ((x + y : 𝓞 K) : K) = (x : K) + y := map_add (algebraMap (𝓞 K) K) x y
theorem ringOfIntegers_coe_natCast (n : ℕ) : ((n : 𝓞 K) : K) = (n : K) := map_natCast (algebraMap (𝓞 K) K) n
theorem ringOfIntegers_coe_one : ((1 : 𝓞 K) : K) = 1 := map_one (algebraMap (𝓞 K) K)

theorem padicComplex_norm_le_one_of_monic_root {z : ℂ_[p]} (P : Polynomial ℤ) (hm : P.Monic)
    (hP : P.eval₂ (Int.castRingHom ℂ_[p]) z = 0) : ‖z‖ ≤ 1 := by
  by_contra! h
  rw [hm.as_sum] at hP
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hP
  rcases Nat.eq_zero_or_pos P.natDegree with hn | hn
  · rw [hn] at hP; simp at hP
  have key : ‖∑ i ∈ Finset.range P.natDegree, (Int.castRingHom ℂ_[p]) (P.coeff i) * z ^ i‖ ≤
      ‖z‖ ^ (P.natDegree - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    have h1 : ‖(Int.castRingHom ℂ_[p]) (P.coeff i)‖ ≤ 1 := by
      rw [eq_intCast]; exact IsUltrametricDist.norm_intCast_le_one (R := ℂ_[p]) _
    have h2 : ‖z‖ ^ i ≤ ‖z‖ ^ (P.natDegree - 1) :=
      pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hi; omega)
    calc _ ≤ 1 * ‖z‖ ^ (P.natDegree - 1) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = _ := one_mul _
  have heq := eq_neg_of_add_eq_zero_left hP
  have h3 : ‖z‖ ^ P.natDegree ≤ ‖z‖ ^ (P.natDegree - 1) := by
    rw [← norm_pow, heq, norm_neg]; exact key
  have h4 : ‖z‖ ^ (P.natDegree - 1) < ‖z‖ ^ P.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

theorem norm_padicEmbedding_integer_le_one (io : K →+* ℂ_[p]) (y : 𝓞 K) : ‖io (y : K)‖ ≤ 1 := by
  obtain ⟨P, hm, hP⟩ := RingOfIntegers.isIntegral_coe y
  refine padicComplex_norm_le_one_of_monic_root P hm ?_
  have := congrArg io hP
  rw [Polynomial.hom_eval₂, map_zero] at this
  rwa [RingHom.ext_int (io.comp (algebraMap ℤ K)) (Int.castRingHom ℂ_[p])] at this

def PadicEmbeddingPrime (io : K →+* ℂ_[p]) : Ideal (𝓞 K) where
  carrier := {y | ‖io (y : K)‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖io ((a + b : 𝓞 K) : K)‖ < 1
    rw [ringOfIntegers_coe_add, map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by
    show ‖io ((0 : 𝓞 K) : K)‖ < 1
    rw [show ((0 : 𝓞 K) : K) = 0 from map_zero (algebraMap (𝓞 K) K), map_zero, norm_zero]
    exact zero_lt_one
  smul_mem' c y hy := by
    show ‖io ((c * y : 𝓞 K) : K)‖ < 1
    rw [ringOfIntegers_coe_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_padicEmbedding_integer_le_one io c)) hy

theorem mem_padicEmbeddingPrime_iff (io : K →+* ℂ_[p]) {y : 𝓞 K} : y ∈ PadicEmbeddingPrime io ↔ ‖io (y : K)‖ < 1 := Iff.rfl

theorem isPrime_padicEmbeddingPrime (io : K →+* ℂ_[p]) : (PadicEmbeddingPrime io).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : 𝓞 K) ∈ PadicEmbeddingPrime io := by rw [h]; exact Submodule.mem_top
    rw [mem_padicEmbeddingPrime_iff, ringOfIntegers_coe_one, map_one, norm_one] at h1
    exact lt_irrefl _ h1
  · rw [mem_padicEmbeddingPrime_iff, mem_padicEmbeddingPrime_iff]
    rw [mem_padicEmbeddingPrime_iff, ringOfIntegers_coe_mul, map_mul, norm_mul] at hxy
    by_contra! hc
    nlinarith [hc.1, hc.2]

theorem norm_prime_padicComplex_eq_inv₃ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  rw [Padic.norm_p] at this
  rw [← this]
  congr 1
  first
    | simp [PadicAlgCl.coe_eq, PadicComplex.coe_natCast]
    | simp
    | exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) p).symm

theorem natCast_mem_padicEmbeddingPrime (io : K →+* ℂ_[p]) : (p : 𝓞 K) ∈ PadicEmbeddingPrime io := by
  rw [mem_padicEmbeddingPrime_iff, ringOfIntegers_coe_natCast, map_natCast, norm_prime_padicComplex_eq_inv₃]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem exists_pow_classNumber_eq_span_singleton (I : Ideal (𝓞 K)) :
    ∃ z : 𝓞 K, I ^ Fintype.card (ClassGroup (𝓞 K)) = Ideal.span {z} := by
  by_cases hI : I = ⊥
  · refine ⟨0, ?_⟩
    rw [hI, Ideal.bot_pow Fintype.card_ne_zero, Ideal.span_singleton_eq_bot.2 rfl]
  · have hm : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
    have h1 : ClassGroup.mk0 ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hm _⟩ = 1 := by
      rw [← SubmonoidClass.mk_pow, map_pow, pow_card_eq_one]
      exact hm
    obtain ⟨z, hz⟩ := (Submodule.isPrincipal_iff _).1 ((ClassGroup.mk0_eq_one_iff _).1 h1)
    exact ⟨z, hz⟩

theorem exists_pow_classNumber_eq_pow_mul_not_mem (P : Ideal (𝓞 K)) [hP : P.IsPrime] (π : 𝓞 K)
    (hπ : P ^ Fintype.card (ClassGroup (𝓞 K)) = Ideal.span {π}) (y : 𝓞 K) (hy : y ≠ 0) :
    ∃ (a : ℕ) (z : 𝓞 K), y ^ Fintype.card (ClassGroup (𝓞 K)) = π ^ a * z ∧ z ∉ P := by
  classical
  have hne : ∃ a, ¬ Ideal.span {y} ≤ P ^ a := by
    by_contra! hall
    have h1 : Ideal.span {y} ≤ ⨅ a, P ^ a := le_iInf hall
    have h2 := le_trans h1 (le_of_eq (Ideal.iInf_pow_eq_bot_of_isDomain P hP.ne_top))
    rw [le_bot_iff, Ideal.span_singleton_eq_bot] at h2
    exact hy h2
  have ha0 := Nat.find_spec hne
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hne = a + 1 := by
    refine ⟨Nat.find hne - 1, ?_⟩
    have : Nat.find hne ≠ 0 := by
      intro h0; rw [h0, pow_zero, Ideal.one_eq_top] at ha0; exact ha0 le_top
    omega
  have hle : Ideal.span {y} ≤ P ^ a := by
    have := Nat.find_min hne (show a < Nat.find hne by omega)
    push_neg at this; exact this
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
  have hJP : ¬ J ≤ P := by
    intro hc'; apply ha0; rw [ha, pow_succ, hJ]; exact Ideal.mul_mono_right hc'
  obtain ⟨z, hz⟩ := exists_pow_classNumber_eq_span_singleton J
  have hyh : Ideal.span {y ^ Fintype.card (ClassGroup (𝓞 K))} = Ideal.span {π ^ a * z} := by
    rw [← Ideal.span_singleton_pow, hJ, mul_pow, ← pow_mul, mul_comm a, pow_mul, hπ, hz,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hyh
  refine ⟨a, z * ↑u⁻¹, ?_, fun hzu => hJP ?_⟩
  · rw [← mul_assoc, ← hu, mul_assoc, Units.mul_inv, mul_one]
  · have hzP : z ∈ P := by
      have e : z = z * ↑u⁻¹ * u := by rw [mul_assoc, Units.inv_mul, mul_one]
      rw [e]; exact P.mul_mem_right _ hzu
    apply Ideal.IsPrime.le_of_pow_le (n := Fintype.card (ClassGroup (𝓞 K)))
    rw [hz, Ideal.span_le, Set.singleton_subset_iff]; exact hzP

theorem le_two_pow_of_ceil_le (x : ℝ) (m : ℕ) (h : ⌈x⌉₊ ≤ m) : x ≤ 2 ^ m := by
  have h1 := Nat.le_ceil x
  have h2 : (m : ℝ) < 2 ^ m := by
    first
      | exact_mod_cast Nat.lt_two_pow_self
      | exact_mod_cast Nat.lt_two_pow_self m
      | exact_mod_cast Nat.lt_two_pow m
  have h3 : (⌈x⌉₊ : ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem house_le_two_pow_of_houseBound {y : 𝓞 K} {s : ℕ} (h : HouseBound s y) : house (y : K) ≤ 2 ^ s := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : K →+* ℂ => ‖φ (y : K)‖₊) ≤ (2 : NNReal) ^ s :=
    Finset.sup'_le _ _ fun φ _ => by rw [← NNReal.coe_le_coe]; simpa using h φ
  exact_mod_cast this

theorem one_le_abs_norm_of_ne_zero (x : 𝓞 K) (hx : x ≠ 0) : 1 ≤ |Algebra.norm ℚ (x : K)| := by
  rw [← Algebra.coe_norm_int]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 hx)

theorem two_le_abs_norm_of_not_isUnit (x : 𝓞 K) (hx : x ≠ 0) (hu : ¬ IsUnit x) : 2 ≤ |Algebra.norm ℚ (x : K)| := by
  have h1 : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  have h2 : |Algebra.norm ℤ x| ≠ 1 := by
    intro h; apply hu
    rw [NumberField.isUnit_iff_norm, RingOfIntegers.coe_norm, ← Algebra.coe_norm_int]
    exact_mod_cast h
  rw [← Algebra.coe_norm_int]
  have : (2 : ℤ) ≤ |Algebra.norm ℤ x| := by
    have := Int.one_le_abs h1; omega
  exact_mod_cast this

theorem exists_integral_primitive_element : ∃ θ : 𝓞 K, Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ ({α} : Finset K)
  have hint : IsIntegral ℤ (y • α) := hy α (Finset.mem_singleton_self α)
  have e : α = ((y : ℚ)⁻¹) • (y • α) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hy0), one_smul]
  have hmem : α ∈ ℚ⟮y • α⟯ := by
    have h2 : ((y : ℚ)⁻¹) • (y • α) ∈ ℚ⟮y • α⟯ :=
      IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self ℚ _)
    rwa [← e] at h2
  have htop : ℚ⟮y • α⟯ = ⊤ := by
    apply eq_top_iff.2
    rw [← hα]
    exact IntermediateField.adjoin_simple_le_iff.2 hmem
  have halg : Algebra.adjoin ℚ {y • α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (y • α)), htop]
    exact IntermediateField.top_toSubalgebra
  exact ⟨⟨y • α, hint⟩, halg⟩

theorem exists_denominator_mul_eq_aeval (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ z : 𝓞 K, ∃ G : Polynomial ℤ, Polynomial.aeval θ G = (d : 𝓞 K) * z := by
  have hθZ : IsIntegral ℤ (θ : K) := RingOfIntegers.isIntegral_coe θ
  have hθQ : IsIntegral ℚ (θ : K) := hθZ.tower_top
  let B := PowerBasis.ofAdjoinEqTop hθQ hθ
  have hgen : B.gen = (θ : K) := rfl
  have hDi : IsIntegral ℤ (Algebra.discr ℚ B.basis) := by
    apply Algebra.discr_isIntegral ℚ
    intro i; rw [PowerBasis.coe_basis, hgen]; exact hθZ.pow _
  obtain ⟨D0, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hDi
  have hD : Algebra.discr ℚ B.basis ≠ 0 := Algebra.discr_not_zero_of_basis ℚ B.basis
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = D0.natAbs := ⟨_, rfl⟩
  have hsign := Int.natAbs_eq D0
  rw [← hn] at hsign
  refine ⟨n, ?_, fun z => ?_⟩
  · rintro rfl; apply hD; rw [← hD0]; rcases hsign with h | h <;> simp [h]
  · have hm := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) hθZ (RingOfIntegers.isIntegral_coe z)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨G, hG⟩ := hm
    rw [hgen] at hG
    change Polynomial.aeval (θ : K) G = _ at hG
    have hK : Polynomial.aeval (θ : K) G = (D0 : K) * z := by
      rw [hG, Algebra.smul_def, ← hD0]; simp
    rcases hsign with h | h
    · refine ⟨G, FaithfulSMul.algebraMap_injective (𝓞 K) K ?_⟩
      rw [← Polynomial.aeval_algebraMap_apply, map_mul, map_natCast]
      change Polynomial.aeval (θ : K) G = (n : K) * (z : K)
      rw [hK, h]; simp
    · refine ⟨-G, FaithfulSMul.algebraMap_injective (𝓞 K) K ?_⟩
      rw [← Polynomial.aeval_algebraMap_apply, map_mul, map_natCast]
      change Polynomial.aeval (θ : K) (-G) = (n : K) * (z : K)
      rw [map_neg, hK, h]; simp

theorem exists_abs_repr_le_mul_house : ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ (α : 𝓞 K) (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)),
    |((RingOfIntegers.basis K).repr α j : ℝ)| ≤ c0 * house (α : K) := by
  classical
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, ∀ (α : 𝓞 K) (i : K →+* ℂ),
      ‖(((integralBasis K).reindex (equivReindex K).symm).repr α i : ℂ)‖ ≤
        c0 * house (algebraMap (𝓞 K) K α) := ⟨_, house.basis_repr_norm_le_const_mul_house K⟩
  refine ⟨max c0 0, le_max_right _ _, fun α j => ?_⟩
  have h1 := hc0 α ((equivReindex K).symm j)
  simp only [Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at h1
  calc _ ≤ c0 * house (α : K) := by exact_mod_cast h1
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _)

theorem exists_bounded_polynomial_of_houseBound (θ : 𝓞 K) (d : ℕ) (G : 𝓞 K → Polynomial ℤ)
    (hG : ∀ z, Polynomial.aeval θ (G z) = (d : 𝓞 K) * z) :
    ∃ D : ℕ, ∀ s (y : 𝓞 K), HouseBound s y → ∃ F : Polynomial ℤ, F.natDegree ≤ D ∧
      (∀ i, |F.coeff i| ≤ 2 ^ (s + D)) ∧ (d : 𝓞 K) * y = Polynomial.aeval θ F := by
  classical
  obtain ⟨c0, hc0, hrep⟩ := exists_abs_repr_le_mul_house (K := K)
  set b := RingOfIntegers.basis K
  let M : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ :=
    fun j => ∑ k ∈ (G (b j)).support, (|(G (b j)).coeff k| : ℝ)
  have hM : ∀ j k, (|((G (b j)).coeff k : ℝ)|) ≤ M j := by
    intro j k
    by_cases h0 : (G (b j)).coeff k = 0
    · rw [h0, Int.cast_zero, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact Finset.single_le_sum (f := fun k => (|((G (b j)).coeff k : ℝ)|)) (fun _ _ => abs_nonneg _)
        (Polynomial.mem_support_iff.2 h0)
  let Dg := ∑ j, (G (b j)).natDegree
  refine ⟨Dg + ⌈c0 * ∑ j, M j⌉₊, fun s y hy => ⟨∑ j, (b.repr y j) • G (b j), ?_, fun i => ?_, ?_⟩⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    calc _ ≤ (G (b j)).natDegree := Polynomial.natDegree_smul_le _ _
      _ ≤ Dg := Finset.single_le_sum (f := fun j => (G (b j)).natDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      _ ≤ _ := Nat.le_add_right _ _
  · have hh := house_le_two_pow_of_houseBound hy
    have key : (|((∑ j, (b.repr y j) • G (b j)).coeff i : ℝ)|) ≤ 2 ^ s * (c0 * ∑ j, M j) := by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_smul, smul_eq_mul]
      push_cast
      calc _ ≤ ∑ j, |(b.repr y j : ℝ) * ((G (b j)).coeff i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (c0 * 2 ^ s) * M j := by
          gcongr with j
          rw [abs_mul]
          refine mul_le_mul ?_ (hM j i) (abs_nonneg _) (by positivity)
          calc _ ≤ c0 * house (y : K) := hrep y j
            _ ≤ _ := mul_le_mul_of_nonneg_left hh hc0
        _ = 2 ^ s * (c0 * ∑ j, M j) := by rw [← Finset.mul_sum]; ring
    have h2 : c0 * ∑ j, M j ≤ 2 ^ (Dg + ⌈c0 * ∑ j, M j⌉₊) := le_two_pow_of_ceil_le _ _ (Nat.le_add_left _ _)
    have h3 : (|((∑ j, (b.repr y j) • G (b j)).coeff i : ℝ)|) ≤ 2 ^ (s + (Dg + ⌈c0 * ∑ j, M j⌉₊)) := by
      rw [pow_add]; exact key.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact_mod_cast h3
  · rw [map_sum]
    simp only [map_zsmul, hG]
    conv_lhs => rw [← b.sum_repr y]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _

theorem exists_bounded_integer_padic_approximation (io : K →+* ℂ_[p]) (R : ℕ) (y0 : 𝓞 K) : ∃ y : 𝓞 K,
    (∀ σ : K →+* ℂ, ‖σ (y : K)‖ ≤ (p : ℝ) ^ R * ∑ j, house ((RingOfIntegers.basis K j : 𝓞 K) : K)) ∧
    ‖io (y : K) - io (y0 : K)‖ ≤ ((p : ℝ) ^ R)⁻¹ := by
  classical
  set b := RingOfIntegers.basis K
  set N : ℤ := (p : ℤ) ^ R with hN
  have hN0 : 0 < N := by rw [hN]; exact pow_pos (by exact_mod_cast hp.out.pos) R
  refine ⟨∑ j, (b.repr y0 j % N) • b j, fun σ => ?_, ?_⟩
  · have e : σ ((∑ j, (b.repr y0 j % N) • b j : 𝓞 K) : K) =
        ∑ j, ((b.repr y0 j % N : ℤ) : ℂ) * σ ((b j : 𝓞 K) : K) := by
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul, zsmul_eq_mul, map_mul, map_intCast]
    rw [e]
    calc _ ≤ ∑ j, ‖((b.repr y0 j % N : ℤ) : ℂ) * σ ((b j : 𝓞 K) : K)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (p : ℝ) ^ R * house ((b j : 𝓞 K) : K) := by
        gcongr with j
        rw [norm_mul, Complex.norm_intCast]
        refine mul_le_mul ?_ (norm_embedding_le_house _ σ) (norm_nonneg _) (by positivity)
        have h1 : 0 ≤ b.repr y0 j % N := Int.emod_nonneg _ hN0.ne'
        have h2 : b.repr y0 j % N < N := Int.emod_lt_of_pos _ hN0
        rw [abs_of_nonneg (by exact_mod_cast h1)]
        have : ((b.repr y0 j % N : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2.le
        simpa [hN] using this
      _ = _ := by rw [Finset.mul_sum]
  · set w := ∑ j, (b.repr y0 j / N) • b j
    have e : y0 = ∑ j, (b.repr y0 j % N) • b j + (p : 𝓞 K) ^ R * w := by
      conv_lhs => rw [← b.sum_repr y0]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [zsmul_eq_mul]
      rw [Int.emod_def, hN]; push_cast; ring
    have eK : (y0 : K) = ((∑ j, (b.repr y0 j % N) • b j : 𝓞 K) : K) + (p : K) ^ R * (w : K) := by
      conv_lhs => rw [e]
      rw [ringOfIntegers_coe_add, ringOfIntegers_coe_mul, ringOfIntegers_coe_pow, ringOfIntegers_coe_natCast]
    rw [eK, map_add, sub_add_cancel_left, norm_neg, map_mul, map_pow, map_natCast, norm_mul, norm_pow,
      norm_prime_padicComplex_eq_inv₃]
    calc _ ≤ ((p : ℝ)⁻¹) ^ R * 1 := mul_le_mul_of_nonneg_left (norm_padicEmbedding_integer_le_one io w) (by positivity)
      _ = _ := by rw [mul_one, inv_pow]

end LUSMvH

end MumfordTateTateForms.LU.S
