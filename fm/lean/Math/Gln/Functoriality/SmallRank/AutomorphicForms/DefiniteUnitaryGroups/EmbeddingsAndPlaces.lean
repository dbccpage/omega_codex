import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AutomorphicHypotheses
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice

open scoped NumberField Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial

namespace DefiniteUnitaryGroup
section
variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E]

theorem int_norm (τ : E →+* Ql l) (a : 𝓞 E) : ‖τ a‖ ≤ 1 :=
  mem_padicClosureIntegers_iff_norm_le_one₂.1 ((Valuation.valuationSubring.integers _).mem_of_integral
    (a.isIntegral_coe.map_of_comp_eq (algebraMap ℤ (Ol l)) τ (RingHom.ext_int _ _)))

noncomputable def nI (τ : E →+* Ql l) : Ideal (𝓞 E) := (IsLocalRing.maximalIdeal (Ol l)).comap
  ((τ.comp (algebraMap (𝓞 E) E)).codRestrict (Ol l) fun a => mem_padicClosureIntegers_iff_norm_le_one₂.2 (int_norm τ a))

instance (τ : E →+* Ql l) : (nI τ).IsPrime := Ideal.comap_isPrime _ _

theorem mem_embeddingIdeal_iff {τ : E →+* Ql l} {a : 𝓞 E} : a ∈ nI τ ↔ ‖τ a‖ < 1 := by
  rw [nI, Ideal.mem_comap, Valuation.mem_maximalIdeal_iff, ← NNReal.coe_lt_coe]; rfl

theorem norm_prime_lt_one₇ : ‖(l : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] _), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem prime_mem_embeddingIdeal (τ : E →+* Ql l) : (l : 𝓞 E) ∈ nI τ := mem_embeddingIdeal_iff.2 (by simpa using norm_prime_lt_one₇)

variable [NumberField E]
noncomputable def placeOfEmbedding₄ (τ : E →+* Ql l) : Pl E := ⟨nI τ, inferInstance, fun e => by
  have := prime_mem_embeddingIdeal τ
  rw [e, Ideal.mem_bot] at this
  exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast this)⟩

theorem norm_le_one_of_plOf_valuation_le_one (τ : E →+* Ql l) {x : E} (h : (placeOfEmbedding₄ τ).valuation E x ≤ 1) :
    ‖τ x‖ ≤ 1 ∧ ((placeOfEmbedding₄ τ).valuation E x < 1 → ‖τ x‖ < 1) := by
  obtain ⟨a, b, e⟩ := (placeOfEmbedding₄ τ).exists_primeCompl_mul_eq_of_integer x h
  have hb : ‖τ (b : 𝓞 E)‖ = 1 := le_antisymm (int_norm τ _) (not_lt.1 fun h => b.2 (mem_embeddingIdeal_iff.2 h))
  have e' : ‖τ x‖ = ‖τ a‖ := by
    rw [← mul_one ‖τ x‖, ← hb, ← norm_mul, ← map_mul]; exact congrArg (‖τ ·‖) e
  rw [e']
  refine ⟨int_norm τ a, fun h' => mem_embeddingIdeal_iff.1 (((placeOfEmbedding₄ τ).valuation_lt_one_iff_mem (K := E) a).1 ?_)⟩
  change (placeOfEmbedding₄ τ).valuation E (algebraMap _ E a) < 1
  rw [← e, map_mul]
  exact mul_lt_one_of_lt_of_le h' ((placeOfEmbedding₄ τ).valuation_le_one _)

theorem placeOfEmbedding_valuation_le_one_iff (τ : E →+* Ql l) (x : E) : (placeOfEmbedding₄ τ).valuation E x ≤ 1 ↔ ‖τ x‖ ≤ 1 := by
  refine ⟨fun h => (norm_le_one_of_plOf_valuation_le_one τ h).1, fun h => not_lt.1 fun h' => ?_⟩
  have h1 : (placeOfEmbedding₄ τ).valuation E x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h'
  have h2 := (norm_le_one_of_plOf_valuation_le_one τ h1.le).2 h1
  have x0 : x ≠ 0 := fun e => by simp [e] at h'
  rw [map_inv₀, norm_inv, inv_lt_one₀ (by simpa using x0)] at h2
  exact h2.not_ge h

theorem norm_le_norm_of_plOf_valuation_le (τ : E →+* Ql l) {x y : E} (h : (placeOfEmbedding₄ τ).valuation E x ≤ (placeOfEmbedding₄ τ).valuation E y) :
    ‖τ x‖ ≤ ‖τ y‖ := by
  by_cases y0 : y = 0
  · simp_all
  have := (placeOfEmbedding_valuation_le_one_iff τ (x / y)).1 (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
  rwa [map_div₀, norm_div, div_le_one (by simpa using y0)] at this

theorem ex_ext (τ : E →+* Ql l) : ∃ φ : Ew E (placeOfEmbedding₄ τ) →+* Ql l, Continuous φ ∧
    (∀ x, φ (algebraMap E _ x) = τ x) ∧ ∀ x, Valued.v x ≤ 1 ↔ ‖φ x‖ ≤ 1 := by
  let b := Module.finBasis ℚ E
  let L := IntermediateField.adjoin ℚ_[l] (Set.range fun i => τ (b i))
  have : FiniteDimensional ℚ_[l] L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : CompleteSpace L := (L.toSubmodule.complete_of_finiteDimensional).completeSpace_coe
  have hL : ∀ x, τ x ∈ L := fun x => by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem L _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  let v := placeOfEmbedding₄ τ
  let f : WithVal (v.valuation E) →+* L := (τ.codRestrict L hL).comp (WithVal.equiv _).toRingHom
  have l0 : (l : E) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (norm_prime_lt_one₇ (l := l))
    filter_upwards [((Valued.isOpen_integer _).preimage (continuous_mul_const
      ((WithVal.equiv (v.valuation E)).symm ((l : E) ^ N)⁻¹))).mem_nhds (x := 0) (by simp)] with x hx
    have := (placeOfEmbedding_valuation_le_one_iff τ (WithVal.equiv _ x * ((l : E) ^ N)⁻¹)).1 hx
    rw [map_mul, map_inv₀, norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.2 ((_root_.map_ne_zero τ).2 (pow_ne_zero _ l0))),
      one_mul, map_pow, map_natCast, norm_pow] at this
    rw [map_zero, dist_zero_right]
    exact this.trans_lt hN
  let φ := L.val.toRingHom.comp ((UniformSpace.Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv E v).toRingHom)
  have h1 : Continuous φ := continuous_subtype_val.comp
    (UniformSpace.Completion.continuous_extension.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion E v))
  have h2 : ∀ e : E, φ (algebraMap E _ e) = τ e := fun e => congrArg Subtype.val
    (UniformSpace.Completion.extensionHom_coe f hf ((WithVal.equiv _).symm e))
  refine ⟨φ, h1, h2, fun x => ?_⟩
  have c := (IsUltrametricDist.isClopen_closedBall (0 : Ql l) one_ne_zero).preimage h1
  simp only [Set.preimage, mem_closedBall_zero_iff] at c
  refine (HeightOneSpectrum.denseRange_algebraMap E v).induction_on x ?_ fun e => ?_
  · simp only [iff_def, Set.ofPred_and]
    exact (isClosed_imp (int_open v) c.1).inter (isClosed_imp c.2 (int_cpt v).isClosed)
  · rw [h2, v_alg, placeOfEmbedding_valuation_le_one_iff]

theorem ex_emb (w : Pl E) (h : (l : 𝓞 E) ∈ w.asIdeal) : ∃ τ : E →+* Ql l, placeOfEmbedding₄ τ = w := by
  let _ : Algebra E Qb := (IsAlgClosed.lift : E →ₐ[ℚ] Qb).toRingHom.toAlgebra
  let j : Qb →+* Ql l := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql l).toRingHom
  obtain ⟨P, hP, e⟩ := ex_above E w
  have lp : l.Prime := Fact.out
  have hj : (nI j).IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _
    (Ideal.IsPrime.isMaximal inferInstance fun e => by
      have : (l : ℤ) ∈ (nI j).comap (algebraMap ℤ Zb) := by simpa using prime_mem_embeddingIdeal j
      rw [e, Ideal.mem_bot] at this
      exact lp.ne_zero (by exact_mod_cast this))
  obtain ⟨g, hg⟩ := same_bot lp hj hP (prime_mem_embeddingIdeal j) (by rw [← e] at h; simpa using h)
  refine ⟨(j.comp (g⁻¹ : G).toRingEquiv.toRingHom).comp (algebraMap E Qb),
    HeightOneSpectrum.ext (Ideal.ext fun a => ?_)⟩
  rw [← e, hg]
  change a ∈ nI _ ↔ algebraMap _ Zb a ∈ g • nI j
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_embeddingIdeal_iff, mem_embeddingIdeal_iff]
  rfl

theorem split_ne [IsCMField E] (h : HasSplitImaginaryQuadratic E l) (w : Pl E) (hw : (l : 𝓞 E) ∈ w.asIdeal) :
    conjPlace E w ≠ w := fun hc => by
  obtain ⟨τ, rfl⟩ := ex_emb w hw
  obtain ⟨d, δ, δ', d0, h1, h2⟩ := h
  have δ0 : δ ≠ 0 := fun e => by simp [e, d0.ne'] at h1
  have c1 : IsCMField.complexConj E δ = -δ := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h1]; simp)).resolve_left fun e => ?_
    obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
    have := IsCMField.complexEmbedding_complexConj E φ δ
    rw [e] at this
    obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 this.symm
    have h3 := congrArg φ h1
    rw [map_pow, hx, map_neg, map_natCast] at h3
    have h4 : x ^ 2 = -(d : ℝ) := by exact_mod_cast h3
    have : (0 : ℝ) < d := by exact_mod_cast d0
    nlinarith [sq_nonneg x]
  obtain ⟨y, hy⟩ : ∃ y : ℚ_[l], τ δ = algebraMap _ _ y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show τ δ ^ 2 = algebraMap _ _ δ' ^ 2 by
      rw [← map_pow, ← map_pow, h1, h2]; simp) with e | e
    exacts [⟨_, e⟩, ⟨-δ', by rw [e, map_neg]⟩]
  have p : 0 < ‖τ δ + τ δ‖ := by rw [← two_mul]; simp [δ0]
  obtain ⟨r, hr⟩ := Padic.rat_dense l y (half_pos p)
  have a : ‖τ δ - r‖ < ‖τ δ + τ δ‖ / 2 := by
    rwa [← PadicAlgCl.norm_extends, map_sub, map_ratCast, ← hy] at hr
  have b := norm_le_norm_of_plOf_valuation_le τ ((val_cPl (placeOfEmbedding₄ τ) (δ - r)).trans (by rw [hc])).le
  rw [map_sub, c1, map_ratCast, map_sub, map_sub, map_neg, map_ratCast] at b
  have := norm_sub_le (τ δ - r) (-τ δ - r)
  rw [show τ δ - r - (-τ δ - r) = τ δ + τ δ by ring] at this
  linarith
end

theorem ex_sqrt (d N : ℕ) (d0 : 0 < d) :
    ∃ (l : ℕ) (_ : Fact l.Prime), N < l ∧ ∃ z : ℚ_[l], z ^ 2 = -(d : ℚ_[l]) := by
  set M := (N + 2).factorial
  have M0 : 0 < M := Nat.factorial_pos _
  obtain ⟨l, hl, h⟩ := Nat.exists_prime_and_dvd (n := d * M ^ 2 + 1) (by
    have : 0 < d * M ^ 2 := by positivity
    omega)
  have h1 : ¬ l ∣ d * M ^ 2 := fun h' => hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h').1 h))
  have h2 : N + 2 < l := not_le.1 fun h' =>
    h1 (((Nat.dvd_factorial hl.pos h').pow two_ne_zero).mul_left _)
  have h3 : ¬ l ∣ 2 * (d * M) := fun h' => by
    rcases hl.dvd_mul.1 h' with h' | h'
    · have := Nat.le_of_dvd two_pos h'; omega
    · exact h1 (by rw [sq, ← mul_assoc]; exact h'.mul_right _)
  have := Fact.mk hl
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := l) (F := (X ^ 2 + C (d : ℤ_[l]) : ℤ_[l][X])) (a := d * M) (by
    have e1 : aeval (d * M : ℤ_[l]) (X ^ 2 + C (d : ℤ_[l]) : ℤ_[l][X]) =
        ((d * (d * M ^ 2 + 1) : ℕ) : ℤ) := by simp; ring
    have e2 : aeval (d * M : ℤ_[l]) (X ^ 2 + C (d : ℤ_[l]) : ℤ_[l][X]).derivative =
        ((2 * (d * M) : ℕ) : ℤ) := by
      rw [derivative_add, derivative_C, add_zero, derivative_X_pow]; simp
    rw [e1, e2, le_antisymm (PadicInt.norm_le_one ((2 * (d * M) : ℕ) : ℤ)) (not_lt.1 fun h' =>
      h3 (Int.natCast_dvd_natCast.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h'))), one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).2 (Int.natCast_dvd_natCast.2 (h.mul_left _)))
  refine ⟨l, this, by omega, z, eq_neg_of_add_eq_zero_left ?_⟩
  have : z ^ 2 + d = 0 := by simpa using hz
  exact_mod_cast congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) this

theorem tEmb : PadicEmbeddingsAndAuxiliaryPrimes := fun E _ _ _ => by
  refine ⟨fun l _ => ?_, fun l _ => split_ne, fun d δ N d0 h => ?_⟩
  · choose φ h1 h2 h3 using ex_ext (l := l) (E := E)
    exact ⟨placeOfEmbedding₄, φ, h1, h2, h3, fun w => ⟨ex_emb w, fun ⟨τ, e⟩ => e ▸ prime_mem_embeddingIdeal τ⟩⟩
  · obtain ⟨l, hl, a, z, hz⟩ := ex_sqrt d N d0
    exact ⟨l, hl, a, d, δ, z, d0, h, hz⟩

end DefiniteUnitaryGroup
