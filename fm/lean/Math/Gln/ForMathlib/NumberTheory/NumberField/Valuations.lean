import Gln.ForMathlib.NumberTheory.NumberField.IdealFactorization

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain WithZero Filter
open scoped Classical Pointwise

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem valuation_coe_eq_exp_neg_multiplicity (v : NonzeroPrime K) {a : 𝓞 K} (ha : a ≠ 0) :
    v.valuation K (a : K) = WithZero.exp (-(multiplicity v.asIdeal (Ideal.span {a}) : ℤ)) := by
  rw [show (a : K) = algebraMap (𝓞 K) K a from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v ha]

theorem neg_log_valuation_coe_eq_idealExponents (v : NonzeroPrime K) {a : 𝓞 K} (ha : a ≠ 0) :
    -WithZero.log (v.valuation K (a : K)) = idealExponents (Ideal.span {a}) v := by
  rw [valuation_coe_eq_exp_neg_multiplicity v ha, WithZero.log_exp, neg_neg, multiplicity_eq_idealExponents (Ideal.span_singleton_eq_bot.not.2 ha)]

theorem exists_eq_coe_div_coe (x : K) : ∃ a b : 𝓞 K, b ≠ 0 ∧ x = (a : K) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

theorem exists_coe_mul_eq_coe (x : K) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∃ z : 𝓞 K, (d : K) * x = z :=
  let ⟨a, b, hb, h⟩ := exists_eq_coe_div_coe x
  ⟨b, hb, a, h ▸ mul_div_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.2 hb)⟩

theorem finite_setOf_log_valuation_ne_zero (x : K) : {v : NonzeroPrime K | -WithZero.log (v.valuation K x) ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_coe_div_coe x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  refine ((idealExponents (Ideal.span {a})).support ∪ (idealExponents (Ideal.span {b})).support).finite_toSet.subset ?_
  intro v hv
  rw [Set.mem_ofPred_eq, map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (RingOfIntegers.coe_ne_zero_iff.2 ha)) ((Valuation.ne_zero_iff _).2 (RingOfIntegers.coe_ne_zero_iff.2 hb)),
    neg_sub] at hv
  have h1 := neg_log_valuation_coe_eq_idealExponents v ha
  have h2 := neg_log_valuation_coe_eq_idealExponents v hb
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff]
  omega

theorem valuation_coe_le_exp_neg_iff (v : NonzeroPrime K) (y : 𝓞 K) (n : ℕ) :
    v.valuation K (y : K) ≤ exp (-(n : ℤ)) ↔ y ∈ v.asIdeal ^ n :=
  (iff_of_eq (congrArg (· ≤ exp (-(n : ℤ))) (v.valuation_of_algebraMap (K := K) y))).trans
    (v.intValuation_le_pow_iff_mem y n)

theorem exp_neg_le_of_toNat_neg_log_le {γ : WithZero (Multiplicative ℤ)} (hγ : γ ≠ 0) {n : ℕ} (hn : (-log γ).toNat ≤ n) :
    exp (-(n : ℤ)) ≤ γ := by
  rw [← exp_log hγ, exp_le_exp]
  omega

theorem eventually_cofinite_not_asIdeal_dvd (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∀ᶠ v : NonzeroPrime K in cofinite, ¬ v.asIdeal ∣ m :=
  (Ideal.finite_factors hm).eventually_cofinite_notMem

theorem not_asIdeal_dvd_span_natCast_of_coprime (k : ℕ) (v : NonzeroPrime K) (h : k.Coprime (Ideal.absNorm v.asIdeal)) :
    ¬ v.asIdeal ∣ Ideal.span {(k : 𝓞 K)} := by
  intro hd
  rw [Ideal.dvd_span_singleton] at hd
  have h1 := Ideal.absNorm_mem v.asIdeal
  obtain ⟨a, b, hab⟩ := (Nat.Coprime.cast (R := 𝓞 K) h)
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact add_mem (Ideal.mul_mem_left _ _ hd) (Ideal.mul_mem_left _ _ h1)

theorem asIdeal_dvd_span_cube_iff (c : 𝓞 K) (v : NonzeroPrime K) : v.asIdeal ∣ Ideal.span {c ^ 3} ↔ v.asIdeal ∣ Ideal.span {c} := by
  simp only [Ideal.dvd_span_singleton]
  exact v.isPrime.pow_mem_iff_mem 3 (by norm_num)

theorem exists_nat_mul_isIntegral_pair (a b : L) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : L) * a) ∧ IsIntegral ℤ ((d : L) * b) := by
  have : Algebra.IsAlgebraic ℤ L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic ℚ L)
  obtain ⟨y, hy, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ({a, b} : Finset L)
  have key : ∀ z : L, IsIntegral ℤ (y • z) → IsIntegral ℤ ((y.natAbs : L) * z) := by
    intro z hz
    rcases Int.natAbs_eq y with h1 | h1
    · rw [h1] at hz; simpa using hz
    · rw [h1] at hz; simpa using hz.neg
  exact ⟨y.natAbs, Int.natAbs_pos.mpr hy, key a (h a (by simp)), key b (h b (by simp))⟩

theorem exp_neg_natCast_anti {j k : ℕ} (h : j ≤ k) : exp (-(k : ℤ)) ≤ exp (-(j : ℤ)) := by
  rw [exp_le_exp]; omega

theorem valuation_lt_one_of_le_exp_neg {w : NonzeroPrime L} {x : L} {k : ℕ} (hk : 0 < k) (h : w.valuation L x ≤ exp (-(k : ℤ))) :
    w.valuation L x < 1 := h.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)

lemma valuation_eq_one_of_sub_one_lt_one (v : NonzeroPrime K) {a : K} (h : v.valuation K (a - 1) < 1) :
    v.valuation K a = 1 :=
  ((v.valuation K).map_eq_of_sub_lt (h.trans_eq (map_one _).symm)).trans (map_one _)

theorem valuation_natCast_eq_one (n : ℕ) (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ Ideal.span {(n : 𝓞 K)}) :
    v.valuation K (n : K) = 1 := by
  simpa using (v.valuation_eq_one_iff_notMem (K := K) (r := n)).2 (mt Ideal.dvd_span_singleton.2 hv)

lemma exists_forall_exp_neg_le {ι : Type*} (S : Finset ι) (f : ι → WithZero (Multiplicative ℤ)) :
    ∃ D : ℕ, ∀ i ∈ S, f i ≠ 0 → WithZero.exp (-(D : ℤ)) ≤ f i :=
  ⟨S.sup fun i => (-WithZero.log (f i)).toNat, fun i hi h0 =>
    exp_neg_le_of_toNat_neg_log_le h0 (Finset.le_sup (f := fun i => (-WithZero.log (f i)).toNat) hi)⟩

lemma exists_valuation_coe_sub_le (v : NonzeroPrime K) {x : K} (hx : v.valuation K x ≤ 1) (k : ℕ) :
    ∃ a : 𝓞 K, v.valuation K ((a : K) - x) ≤ WithZero.exp (-(k : ℤ)) := by
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx
    (Units.mk0 (WithZero.exp (-(k : ℤ))) WithZero.exp_ne_zero)
  exact ⟨a, ha.le⟩

theorem exists_unitPart_hom (v : NonzeroPrime K) : ∃ u : Kˣ →* Kˣ, (∀ x, v.valuation K (u x : K) = 1) ∧
    ∀ x : Kˣ, v.valuation K (x : K) = 1 → u x = x := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have h0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hx0 : ∀ x : Kˣ, v.valuation K (x : K) ≠ 0 := fun x => by simp
  refine ⟨MonoidHom.mk' (fun x => x * Units.mk0 π h0 ^ WithZero.log (v.valuation K (x : K))) ?_, ?_, ?_⟩
  · intro x y
    rw [Units.val_mul, map_mul, WithZero.log_mul (hx0 x) (hx0 y), zpow_add]
    exact mul_mul_mul_comm _ _ _ _
  · intro x
    simp only [MonoidHom.mk'_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_mul,
      map_zpow₀, hπ]
    rw [← WithZero.exp_zsmul]
    nth_rewrite 1 [← WithZero.exp_log (hx0 x)]
    rw [← WithZero.exp_add]; simp
  · intro x hx
    simp [hx]

section
variable {R Γ ι : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]

theorem valuation_prod_le_one (V : Valuation R Γ) (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, V (f i) ≤ 1) :
    V (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]; exact Finset.prod_le_one' hf

theorem valuation_prod_sub_prod_le (V : Valuation R Γ) (ε : Γ) (s : Finset ι) (f g : ι → R) (hf : ∀ i ∈ s, V (f i) ≤ 1)
    (hg : ∀ i ∈ s, V (g i) ≤ 1) (h : ∀ i ∈ s, V (f i - g i) ≤ ε) :
    V (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ε := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf hg h
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i
        = f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i by ring]
    refine V.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' hf.1 (ih hf.2 hg.2 h.2)).trans_eq (one_mul _)
    · rw [map_mul]; exact (mul_le_mul' h.1 (valuation_prod_le_one V s g hg.2)).trans_eq (mul_one _)

theorem valuation_prod_one_add_sub_le (V : Valuation R Γ) (ε : Γ) (hε : ε ≤ 1) (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, V (f i) ≤ ε) :
    V (∏ i ∈ s, (1 + f i) - 1 - ∑ i ∈ s, f i) ≤ ε * ε := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf
    have h1 : V (1 + f a) ≤ 1 := V.map_add_le (le_of_eq V.map_one) (hf.1.trans hε)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      show (1 + f a) * ∏ i ∈ s, (1 + f i) - 1 - (f a + ∑ i ∈ s, f i)
        = (1 + f a) * (∏ i ∈ s, (1 + f i) - 1 - ∑ i ∈ s, f i) + f a * ∑ i ∈ s, f i by ring]
    refine V.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' h1 (ih hf.2)).trans_eq (one_mul _)
    · rw [map_mul]; exact mul_le_mul' hf.1 (V.map_sum_le hf.2)

end

theorem untopD_emultiplicity_eq_multiplicity (v : NonzeroPrime K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    (emultiplicity v.asIdeal m).untopD 1 = multiplicity v.asIdeal m := by
  rw [(FiniteMultiplicity.of_prime_left v.prime hm).emultiplicity_eq_multiplicity]; rfl

theorem untopD_emultiplicity_pos {v : NonzeroPrime K} {m : Ideal (𝓞 K)} (hv : v.asIdeal ∣ m) :
    0 < (emultiplicity v.asIdeal m).untopD 1 := by
  rcases eq_or_ne m ⊥ with rfl | hm
  · rw [← Ideal.zero_eq_bot, emultiplicity_zero]; exact one_pos
  rw [untopD_emultiplicity_eq_multiplicity v hm]
  exact multiplicity_asIdeal_pos hm hv

theorem valuation_coe_le_exp_neg_untopD_emultiplicity_of_mem {m : Ideal (𝓞 K)} (y : 𝓞 K) (hy : y ∈ m) (v : NonzeroPrime K) :
    v.valuation K (y : K) ≤ exp (-((emultiplicity v.asIdeal m).untopD 1 : ℕ) : ℤ) := by
  refine (valuation_coe_le_exp_neg_iff v y _).2 (Ideal.le_of_dvd ?_ hy)
  rcases eq_or_ne m ⊥ with rfl | hm
  · exact dvd_zero _
  · rw [untopD_emultiplicity_eq_multiplicity v hm]; exact pow_multiplicity_dvd _ _

end AlgebraicNumberTheory
