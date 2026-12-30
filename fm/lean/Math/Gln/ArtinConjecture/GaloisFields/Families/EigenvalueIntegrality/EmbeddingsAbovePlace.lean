import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.Integrality
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open DworkFamily.St (Ql)
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

lemma norm_le_of_int {y : Ql p} (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨P, hP, hz⟩ := hy
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree] at hz
  simp only [map_one, one_mul] at hz
  have hn : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · simp [h0] at hz
    · exact h0
  have hlt : ‖∑ k ∈ Finset.range P.natDegree, (algebraMap ℤ (Ql p)) (P.coeff k) * y ^ k‖ < ‖y‖ ^ P.natDegree := by
    obtain ⟨k, hk, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 hn.ne') (fun k => (algebraMap ℤ (Ql p)) (P.coeff k) * y ^ k)
    refine hle.trans_lt ?_
    rw [norm_mul, norm_pow]
    calc ‖(algebraMap ℤ (Ql p)) (P.coeff k)‖ * ‖y‖ ^ k ≤ 1 * ‖y‖ ^ k :=
          mul_le_mul_of_nonneg_right (by simpa using IsUltrametricDist.norm_intCast_le_one (Ql p) (P.coeff k)) (by positivity)
      _ = ‖y‖ ^ k := one_mul _
      _ < ‖y‖ ^ P.natDegree := pow_lt_pow_right₀ hc (Finset.mem_range.1 hk)
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_pow] at hlt
  exact lt_irrefl _ hlt

lemma norm_int (ι : K →+* Ql p) (x : 𝓞 K) : ‖ι x‖ ≤ 1 :=
  norm_le_of_int (map_isIntegral_int ι (RingOfIntegers.isIntegral_coe x))

lemma norm_p : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap', Padic.norm_p]

lemma norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def EmbeddingPrime₂ (ι : K →+* Ql p) : Ideal (𝓞 K) where
  carrier := {x | ‖ι x‖ < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_int ι r)) hx

lemma mem_embeddingPrime {ι : K →+* Ql p} {x : 𝓞 K} : x ∈ EmbeddingPrime₂ ι ↔ ‖ι x‖ < 1 := Iff.rfl

lemma embeddingPrime_isPrime (ι : K →+* Ql p) : (EmbeddingPrime₂ ι).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · have := mem_embeddingPrime.1 (show (1 : 𝓞 K) ∈ EmbeddingPrime₂ ι from h ▸ Submodule.mem_top)
    simp at this
  · simp only [mem_embeddingPrime, map_mul, norm_mul] at *
    by_contra hc
    push Not at hc
    nlinarith [hc.1, hc.2]

lemma natCast_mem_embeddingPrime (ι : K →+* Ql p) : (p : 𝓞 K) ∈ EmbeddingPrime₂ ι := by
  rw [mem_embeddingPrime]; simpa using norm_p_lt

def pl (ι : K →+* Ql p) : HeightOneSpectrum (𝓞 K) :=
  ⟨EmbeddingPrime₂ ι, embeddingPrime_isPrime ι, fun h => by
    have := natCast_mem_embeddingPrime ι
    rw [h, Ideal.mem_bot] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)⟩

lemma finite_above : Finite {v : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∈ v.asIdeal} := by
  have h := Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)})
    (by simpa using (Fact.out : p.Prime).ne_zero)
  exact (h.subset (show {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} ⊆ _ from
    fun v hv => Ideal.dvd_span_singleton.2 hv)).to_subtype

lemma exists_alpha (w : HeightOneSpectrum (𝓞 K)) :
    ∃ α : 𝓞 K, α ∈ w.asIdeal ∧ α ∉ w.asIdeal ^ 2 ∧
      ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v ≠ w → α ∉ v.asIdeal := by
  obtain ⟨π, hπ, hπ2⟩ : ∃ π ∈ w.asIdeal, π ∉ w.asIdeal ^ 2 := by
    apply SetLike.exists_of_lt
    simpa using Ideal.pow_right_strictAnti w.asIdeal w.ne_bot w.isPrime.ne_top (show 1 < 2 by norm_num)
  have := finite_above (p := p) (K := K)
  let S := {v : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∈ v.asIdeal}
  have : Fintype S := Fintype.ofFinite S
  let s : Finset (HeightOneSpectrum (𝓞 K)) := insert w ((Finset.univ : Finset S).image Subtype.val)
  obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun v => v.asIdeal) (fun _ => 2)
    (fun v _ => v.prime) (fun a _ b _ h => fun e => h (HeightOneSpectrum.ext e))
    (fun v => if v.1 = w then π else 1)
  have hw := hα w (by simp [s])
  simp only [if_true] at hw
  refine ⟨α, ?_, ?_, fun v hv hne h => ?_⟩
  · simpa using add_mem (Ideal.pow_le_self two_ne_zero hw) hπ
  · exact fun h => hπ2 (by simpa using sub_mem h hw)
  · have h1 := hα v (by simp [s, S, hv])
    rw [if_neg hne] at h1
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h (Ideal.pow_le_self two_ne_zero h1)))

lemma ind_norm {w : HeightOneSpectrum (𝓞 K)} (hw : (p : 𝓞 K) ∈ w.asIdeal) {α : 𝓞 K} (h1 : α ∈ w.asIdeal)
    (h2 : α ∉ w.asIdeal ^ 2) (ι : K →+* Ql p) (hι : ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ ‖ι x‖ < 1) :
    ‖ι α‖ ^ (w.asIdeal.ramificationIdx ℤ) = (p : ℝ)⁻¹ := by
  set e := w.asIdeal.ramificationIdx ℤ with he
  have hunit : ∀ x : 𝓞 K, x ∉ w.asIdeal → ‖ι x‖ = 1 := fun x hx =>
    le_antisymm (norm_int ι x) (not_lt.1 fun h => hx ((hι x).2 h))
  have hp0 : Ideal.span {(p : 𝓞 K)} ≠ 0 := by
    simpa using (Fact.out : p.Prime).ne_zero
  have hα0 : Ideal.span {α} ≠ 0 := by
    simp; rintro rfl; exact h2 (Submodule.zero_mem _)
  obtain ⟨A, hA, hAw⟩ : ∃ A : Ideal (𝓞 K), Ideal.span {(p : 𝓞 K)} = w.asIdeal ^ e * A ∧ ¬ A ≤ w.asIdeal := by
    have hm : emultiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) = e := by
      have hu : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
        refine ((PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).irreducible).eq_of_le
          (Ideal.IsPrime.under ℤ w.asIdeal).ne_top ?_).symm
        rw [Ideal.span_singleton_le_iff_mem]
        simpa using hw
      have hf : FiniteMultiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) := FiniteMultiplicity.of_prime_left w.prime hp0
      rw [hf.emultiplicity_eq_multiplicity, he]
      norm_cast
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx (w.asIdeal.under ℤ) w.asIdeal (by
        rw [hu]; simpa using (Fact.out : p.Prime).ne_zero)]
      refine (Ideal.ramificationIdx'_spec ?_ ?_).symm
      · rw [hu, Ideal.map_span, Set.image_singleton, map_natCast]
        exact Ideal.dvd_iff_le.1 (pow_multiplicity_dvd _ _)
      · rw [hu, Ideal.map_span, Set.image_singleton, map_natCast, ← Ideal.dvd_iff_le]
        exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    obtain ⟨h3, h4⟩ := emultiplicity_eq_coe.1 hm
    obtain ⟨A, hA⟩ := h3
    exact ⟨A, hA, fun hle => h4 (by
      rw [hA, pow_succ]; exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle))⟩
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h1)
  have hJw : ¬ J ≤ w.asIdeal := fun hle => h2 (by
    have : Ideal.span {α} ≤ w.asIdeal ^ 2 := by rw [hJ, pow_two]; exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self _))
  have key : Ideal.span {α} ^ e * A = Ideal.span {(p : 𝓞 K)} * J ^ e := by
    rw [hA, hJ, mul_pow]; ring
  obtain ⟨z, hz, hz'⟩ := SetLike.not_le_iff_exists.1 hAw
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ J ^ e, y ∉ w.asIdeal :=
    SetLike.not_le_iff_exists.1 fun hle => hJw ((w.isPrime.pow_le_iff (Ideal.ramificationIdx_pos _ _).ne').1 hle)
  rw [Ideal.span_singleton_pow] at key
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.mul_le_left (I := Ideal.span {(p : 𝓞 K)}) (J := J ^ e)
    (key ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (α ^ e)) hz))
  obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton'.1 (Ideal.mul_le_left (I := Ideal.span {α ^ e}) (J := A)
    (key.symm ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (p : 𝓞 K)) hy))
  have e1 := congrArg (fun x : 𝓞 K => ‖ι x‖) hu
  have e2 := congrArg (fun x : 𝓞 K => ‖ι x‖) hu'
  simp only [map_mul, map_pow, norm_mul, norm_pow, map_natCast, norm_p, hunit z hz', hunit y hy', mul_one] at e1 e2
  refine le_antisymm ?_ ?_
  · rw [← e1]; exact mul_le_of_le_one_left (by positivity) (norm_int ι u)
  · rw [← e2]; exact mul_le_of_le_one_left (by positivity) (norm_int ι u')

lemma card_eq {w : HeightOneSpectrum (𝓞 K)} (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    (Nat.card {ι : K →+* Ql p // ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ ‖ι x‖ < 1} : ℝ) / (w.asIdeal.ramificationIdx ℤ : ℝ) =
      -Real.logb p ‖((Ideal.absNorm w.asIdeal : ℕ) : Ql p)‖ := by
  obtain ⟨α, h1, h2, h3⟩ := exists_alpha (p := p) w
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h1)
  set e := w.asIdeal.ramificationIdx ℤ with he
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Ideal.ramificationIdx_pos _ _).ne'
  let A : (K →+* Ql p) → Prop := fun ι => ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ ‖ι x‖ < 1
  have ho : ∀ ι, ¬ A ι → ‖ι α‖ = 1 := by
    intro ι h
    refine le_antisymm (norm_int ι α) (not_lt.1 fun hl => h3 (pl ι) (natCast_mem_embeddingPrime ι) ?_ hl)
    intro e'
    exact h fun x => by rw [← e']; rfl
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ J, ∀ ι : K →+* Ql p, ‖ι z‖ = 1 := by
    have ht : J ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      have hpM : (p : 𝓞 K) ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      let v : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, fun h => by
        rw [h, Ideal.mem_bot] at hpM
        exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hpM)⟩
      have hαM : α ∈ M := by
        have : Ideal.span {α} ≤ J := hJ ▸ Ideal.mul_le_right
        exact hle (Ideal.mem_sup_left (this (Ideal.mem_span_singleton_self α)))
      by_cases hv : v = w
      · refine h2 ?_
        have hJw : J ≤ w.asIdeal := hv ▸ le_sup_left.trans hle
        have : Ideal.span {α} ≤ w.asIdeal ^ 2 := by rw [hJ, pow_two]; exact Ideal.mul_mono_right hJw
        exact this (Ideal.mem_span_singleton_self _)
      · exact h3 v hpM hv hαM
    obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.1 (ht ▸ Submodule.mem_top (x := (1 : 𝓞 K)))
    refine ⟨z, hz, fun ι => le_antisymm (norm_int ι z) (not_lt.1 fun h => ?_)⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    have : (1 : 𝓞 K) ∈ EmbeddingPrime₂ ι := hzy ▸ add_mem (mem_embeddingPrime.2 h) ((EmbeddingPrime₂ ι).mul_mem_left r (natCast_mem_embeddingPrime ι))
    exact (embeddingPrime_isPrime ι).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hN : ∀ x : 𝓞 K, ‖((Ideal.absNorm (Ideal.span {x}) : ℕ) : Ql p)‖ = ∏ ι : K →+* Ql p, ‖ι x‖ := by
    intro x
    have hq := Algebra.norm_eq_prod_embeddings ℚ (Ql p) (x : K)
    rw [← Algebra.coe_norm_int, map_intCast] at hq
    rw [Ideal.absNorm_span_singleton, ← norm_prod]
    have hR : (∏ ι : K →+* Ql p, ι x) = ∏ σ : K →ₐ[ℚ] Ql p, σ x :=
      Fintype.prod_equiv (RingHom.equivRatAlgHom K (Ql p)) _ _ fun ι => rfl
    rw [hR, ← hq]
    rcases Int.natAbs_eq (Algebra.norm ℤ x) with h | h
    · conv_rhs => rw [h, Int.cast_natCast]
    · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
  have hJ1 : ‖((Ideal.absNorm J : ℕ) : Ql p)‖ = 1 := by
    refine le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _) ?_
    obtain ⟨c, hc⟩ := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hz)
    have := hN z
    rw [hc, Nat.cast_mul, norm_mul, Finset.prod_eq_one fun ι _ => hz1 ι] at this
    calc (1 : ℝ) = _ := this.symm
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have hq : ‖((Ideal.absNorm w.asIdeal : ℕ) : Ql p)‖ = ∏ ι : K →+* Ql p, ‖ι α‖ := by
    rw [← hN α, hJ, map_mul, Nat.cast_mul, norm_mul, hJ1, mul_one]
  have hone : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlog : ∀ ι, A ι → Real.logb p ‖ι α‖ = -1 / e := by
    intro ι h
    have := congrArg (Real.logb p) (ind_norm hw h1 h2 ι h)
    rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one hone, ← he] at this
    field_simp
    linarith
  have hne : ∀ ι : K →+* Ql p, ‖ι α‖ ≠ 0 := by
    intro ι
    rw [norm_ne_zero_iff, map_ne_zero]
    rintro h
    exact h2 (by rw [show α = 0 from RingOfIntegers.ext h]; exact Submodule.zero_mem _)
  rw [hq, Real.logb_prod _ _ fun ι _ => hne ι, ← Finset.sum_subset (Finset.filter_subset A Finset.univ)
    (fun ι _ h => by rw [ho ι (by simpa using h), Real.logb_one]),
    Finset.sum_congr rfl (fun ι h => hlog ι (Finset.mem_filter.1 h).2), Finset.sum_const,
    Nat.card_eq_fintype_card, Fintype.card_subtype, nsmul_eq_mul]
  ring

lemma emb_ext {w : HeightOneSpectrum (𝓞 K)} (ι : K →+* Ql p) (hι : ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ ‖ι x‖ < 1) :
    ∃ σ : w.adicCompletion K →+* Ql p, Continuous σ ∧ σ.comp (algebraMap K (w.adicCompletion K)) = ι := by
  let g : WithVal (w.valuation K) →+* Ql p := ι.comp (WithVal.equiv (w.valuation K)).toRingHom
  have hg : Continuous g := by
    refine continuous_of_continuousAt_zero g ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
    let c : WithVal (w.valuation K) := (WithVal.equiv (w.valuation K)).symm ((p : K) ^ k)
    have hc : (Valued.v : Valuation (WithVal (w.valuation K)) _).restrict c ≠ 0 := by
      simp [c, (Fact.out : p.Prime).ne_zero]
    filter_upwards [(Valued.isOpen_ball (WithVal (w.valuation K)) _).mem_nhds
      (show (0 : WithVal (w.valuation K)) ∈ {x | Valued.v.restrict x < Valued.v.restrict c} by
        simpa using zero_lt_iff.2 hc)] with x hx
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ hk
    have hx' : w.valuation K (WithVal.equiv _ x) ≤ w.valuation K ((p : K) ^ k) := by
      exact ((Valuation.restrict_lt_iff _).1 hx).le
    have hp : ((p : K) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    obtain ⟨a, d, had⟩ := w.exists_primeCompl_mul_eq_of_integer (WithVal.equiv _ x / (p : K) ^ k) (by
      rw [map_div₀]; exact div_le_one_of_le₀ hx' zero_le')
    have e := congrArg (fun z => ‖ι z‖) had
    have hd : ‖ι (algebraMap (𝓞 K) K d)‖ = 1 :=
      le_antisymm (norm_int ι _) (not_lt.1 fun h => d.2 ((hι _).2 h))
    simp only [map_mul, map_div₀, map_pow, map_natCast, norm_mul, norm_div, norm_pow, hd, mul_one] at e
    change ‖ι (WithVal.equiv _ x)‖ ≤ _
    rw [div_eq_iff (pow_ne_zero _ (by rw [norm_p]; simp [(Fact.out : p.Prime).ne_zero]))] at e
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (norm_int ι a)
  obtain ⟨s, hs⟩ : ∃ s : Finset K, Submodule.span ℚ (s : Set K) = ⊤ := Module.finite_def.1 inferInstance
  let E : IntermediateField ℚ_[p] (Ql p) := IntermediateField.adjoin ℚ_[p] (ι '' (s : Set K))
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have hE : ∀ x, ι x ∈ E := by
    intro x
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (show x ∈ Submodule.span ℚ (s : Set K) from hs ▸ Submodule.mem_top)
    · exact fun y hy => IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem _ hy)
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
    · intro r y _ hy; rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem E r) hy
  let gE : WithVal (w.valuation K) →+* E := g.codRestrict E fun x => hE _
  have hgE : Continuous gE := hg.subtype_mk _
  refine ⟨(E.val.toRingHom.comp (UniformSpace.Completion.extensionHom gE hgE)).comp (HeightOneSpectrum.adicCompletion.equiv K w).toRingHom,
    (continuous_subtype_val.comp UniformSpace.Completion.continuous_extension).comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion K w),
    RingHom.ext fun x => ?_⟩
  change ((UniformSpace.Completion.extensionHom gE hgE
    ((WithVal.equiv (w.valuation K)).symm x : (w.valuation K).Completion) : E) : Ql p) = _
  rw [UniformSpace.Completion.extensionHom_coe]
  rfl

lemma norm_unif {w : HeightOneSpectrum (𝓞 K)} (σ : w.adicCompletion K →+* Ql p) (hσ : Continuous σ)
    (π : w.adicCompletion K) (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) (α : 𝓞 K) (h1 : α ∈ w.asIdeal)
    (h2 : α ∉ w.asIdeal ^ 2) : ‖σ π‖ = ‖σ (algebraMap K (w.adicCompletion K) α)‖ := by
  have hb : ∀ x : w.adicCompletion K, Valued.v x ≤ 1 → ‖σ x‖ ≤ 1 := by
    intro x hx
    by_contra hc
    push Not at hc
    have hlt : Valued.v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have hs : ∀ y : w.adicCompletion K, Valued.v y < 1 → ‖σ y‖ < 1 := by
      intro y hy
      have h3 := (hσ.tendsto 0).comp (Valued.tendsto_zero_pow_of_v_lt_one hy)
      rw [map_zero] at h3
      exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (by simpa [Function.comp_def] using h3)
    have hπ0 : σ π ≠ 0 := by
      rw [map_ne_zero]; rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ‖σ π‖) hc
    have h5 := hs (x ^ m * π) (by
      rw [map_mul, map_pow]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hx)) hlt)
    rw [map_mul, map_pow, norm_mul, norm_pow] at h5
    rw [div_lt_iff₀ (norm_pos_iff.2 hπ0)] at hm
    linarith
  have hα : Valued.v (algebraMap K (w.adicCompletion K) α) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    refine le_antisymm ?_ ?_
    · simpa using (w.intValuation_le_pow_iff_mem α 1).2 (by simpa using h1)
    · by_contra h
      push Not at h
      refine h2 ((w.intValuation_le_pow_iff_mem α 2).1 ?_)
      have h0 : w.intValuation α ≠ 0 := by
        intro h0
        exact h2 ((w.intValuation_le_pow_iff_mem α 2).1 (by rw [h0]; exact zero_le))
      rw [← WithZero.exp_log h0, WithZero.exp_lt_exp] at h
      rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
      push_cast
      omega
  have hα0 : algebraMap K (w.adicCompletion K) α ≠ 0 := by
    intro h; rw [h, map_zero] at hα; exact WithZero.exp_ne_zero hα.symm
  have hπ0 : π ≠ 0 := by
    intro h; rw [h, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  refine le_antisymm ?_ ?_
  · have := hb (π / algebraMap K (w.adicCompletion K) α) (by rw [map_div₀, hπ, hα, div_self WithZero.exp_ne_zero])
    rw [map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero σ).2 hα0))] at this
    exact this
  · have := hb (algebraMap K (w.adicCompletion K) α / π) (by rw [map_div₀, hπ, hα, div_self WithZero.exp_ne_zero])
    rw [map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero σ).2 hπ0))] at this
    exact this

end ArtinGaloisProofs.EigenvalueIntegrality
