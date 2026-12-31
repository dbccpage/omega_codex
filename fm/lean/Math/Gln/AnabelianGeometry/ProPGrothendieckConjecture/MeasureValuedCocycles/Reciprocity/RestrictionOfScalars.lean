import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField UniqueFactorizationMonoid
open scoped Pointwise
section
variable {K A B : Type} [Field K] [NumberField K] [CommGroup A] [CommGroup B]

theorem idealExtension_mul₂ (d : Ideal (𝓞 K) → A) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : om d (I * J) = om d I * om d J := by
  simp only [om, normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

theorem idealExtension_top₂ (d : Ideal (𝓞 K) → A) : om d ⊤ = 1 := by
  rw [← Ideal.one_eq_top, om, normalizedFactors_one]; simp

theorem om_bot_eq_one (d : Ideal (𝓞 K) → A) : om d ⊥ = 1 := by
  rw [← Ideal.zero_eq_bot, om, normalizedFactors_zero]; simp

theorem idealExtension_pow (d : Ideal (𝓞 K) → A) (I : Ideal (𝓞 K)) (n : ℕ) : om d (I ^ n) = om d I ^ n := by
  simp only [om, normalizedFactors_pow, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem ringOfIntegers_ne_bot_of_isMaximal {q : Ideal (𝓞 K)} (hq : q.IsMaximal) : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField K)

theorem om_of_isMaximal (d : Ideal (𝓞 K) → A) {q : Ideal (𝓞 K)} (hq : q.IsMaximal) : om d q = d q := by
  have h : Irreducible q := (Ideal.prime_of_isPrime (ringOfIntegers_ne_bot_of_isMaximal hq) hq.isPrime).irreducible
  rw [om, normalizedFactors_irreducible h]; simp

theorem mem_normalizedFactors_iff_isMaximal_and_le {I q : Ideal (𝓞 K)} (hI : I ≠ ⊥) : q ∈ normalizedFactors I ↔ q.IsMaximal ∧ I ≤ q := by
  rw [Ideal.mem_normalizedFactors_iff hI]
  refine ⟨fun h => ⟨h.1.isMaximal ?_, h.2⟩, fun h => ⟨h.1.isPrime, h.2⟩⟩
  rintro rfl
  exact hI (le_bot_iff.1 h.2)

theorem om_congr_of_isMaximal {d d' : Ideal (𝓞 K) → A} {I : Ideal (𝓞 K)} (h : ∀ q, q.IsMaximal → I ≤ q → d q = d' q) : om d I = om d' I := by
  by_cases hI : I = ⊥
  · rw [hI, om_bot_eq_one, om_bot_eq_one]
  · exact congrArg Multiset.prod (Multiset.map_congr rfl fun q hq => h q ((mem_normalizedFactors_iff_isMaximal_and_le hI).1 hq).1 ((mem_normalizedFactors_iff_isMaximal_and_le hI).1 hq).2)

theorem idealExtension_map (f : A →* B) (d : Ideal (𝓞 K) → A) (I : Ideal (𝓞 K)) : om (fun q => f (d q)) I = f (om d I) := by
  simp only [om, map_multiset_prod, Multiset.map_map, Function.comp_def]

theorem om_mul_fun (d d' : Ideal (𝓞 K) → A) (I : Ideal (𝓞 K)) : om (fun q => d q * d' q) I = om d I * om d' I := by
  simp only [om, Multiset.prod_map_mul]

theorem idealExtension_const_one (I : Ideal (𝓞 K)) : om (fun _ => (1 : A)) I = 1 := by simp [om]

theorem idealExtension_mem_subgroup (d : Ideal (𝓞 K) → A) (H : Subgroup A) {I : Ideal (𝓞 K)} (h : ∀ q, q.IsMaximal → I ≤ q → d q ∈ H) : om d I ∈ H := by
  by_cases hI : I = ⊥
  · rw [hI, om_bot_eq_one]; exact H.one_mem
  · refine H.multiset_prod_mem _ fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 ha
    exact h q ((mem_normalizedFactors_iff_isMaximal_and_le hI).1 hq).1 ((mem_normalizedFactors_iff_isMaximal_and_le hI).1 hq).2

theorem idealExtension_eq_of_map_mul (F : Ideal (𝓞 K) → A) (h1 : F ⊤ = 1) (hm : ∀ I J, I ≠ ⊥ → J ≠ ⊥ → F (I * J) = F I * F J) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : om F I = F I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx => rw [Ideal.isUnit_iff.1 hx, idealExtension_top₂, h1]
  | h₃ a q ha hq ih =>
    rw [idealExtension_mul₂ F hq.ne_zero ha, hm _ _ hq.ne_zero ha, ih ha, om_of_isMaximal F ((Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero)]

omit [NumberField K] in
theorem idealCoprime_iff {m : ℕ} {I : Ideal (𝓞 K)} : IsNonzeroCoprimeIdeal m I ↔ I ≠ ⊥ ∧ ∀ q : Ideal (𝓞 K), q.IsMaximal → I ≤ q → (m : 𝓞 K) ∉ q := by
  refine and_congr_right fun _ => ⟨fun h q hq hI hm => hq.ne_top (top_le_iff.1 (h ▸ sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 hm))), fun h => ?_⟩
  by_contra e
  obtain ⟨q, hq, hl⟩ := Ideal.exists_le_maximal _ e
  exact h q hq (le_sup_left.trans hl) ((Ideal.span_singleton_le_iff_mem _).1 (le_sup_right.trans hl))

omit [NumberField K] in
theorem idealCoprime_mul_iff {m : ℕ} {I J : Ideal (𝓞 K)} : IsNonzeroCoprimeIdeal m (I * J) ↔ IsNonzeroCoprimeIdeal m I ∧ IsNonzeroCoprimeIdeal m J := by
  simp only [idealCoprime_iff, ne_eq, Ideal.mul_eq_bot, not_or]
  refine ⟨fun h => ⟨⟨h.1.1, fun q hq e => h.2 q hq (Ideal.mul_le_left.trans e)⟩, h.1.2, fun q hq e => h.2 q hq (Ideal.mul_le_right.trans e)⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, fun q hq e => ?_⟩⟩
  exact (hq.isPrime.mul_le.1 e).elim (h.1.2 q hq) (h.2.2 q hq)

omit [NumberField K] in
theorem idealCoprime_top (m : ℕ) : IsNonzeroCoprimeIdeal m (⊤ : Ideal (𝓞 K)) := ⟨top_ne_bot, top_sup_eq _⟩

omit [NumberField K] in
theorem idealCoprime_pow {m : ℕ} {I : Ideal (𝓞 K)} (h : IsNonzeroCoprimeIdeal m I) (n : ℕ) : IsNonzeroCoprimeIdeal m (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact idealCoprime_top m
  | succ n ih => rw [pow_succ]; exact idealCoprime_mul_iff.2 ⟨ih, h⟩

theorem idealCoprime_iff_notMem_of_isMaximal {m : ℕ} {q : Ideal (𝓞 K)} (hq : q.IsMaximal) : IsNonzeroCoprimeIdeal m q ↔ (m : 𝓞 K) ∉ q :=
  idealCoprime_iff.trans ⟨fun h => h.2 q hq le_rfl, fun h => ⟨ringOfIntegers_ne_bot_of_isMaximal hq, fun _ hr e => hq.eq_of_le hr.ne_top e ▸ h⟩⟩

omit [NumberField K] in
theorem idealCoprime_span_of_dvd_sub_one {m : ℕ} {ν : 𝓞 K} (h0 : ν ≠ 0) (h : (m : 𝓞 K) ∣ ν - 1) : IsNonzeroCoprimeIdeal m (Ideal.span {ν}) := by
  refine idealCoprime_iff.2 ⟨by simpa using h0, fun q hq e hm => hq.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
  have := q.sub_mem ((Ideal.span_singleton_le_iff_mem _).1 e) (q.mem_of_dvd h hm)
  simpa using this
end
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem galoisRestrictScalars_apply (E : IntermediateField K Ω) (g : Ω ≃ₐ[E] Ω) (z : Ω) : rs E g z = g z := rfl
theorem galoisRestrictScalars_smul (E : IntermediateField K Ω) (g : Ω ≃ₐ[E] Ω) (z : 𝓞 Ω) : rs E g • z = g • z := rfl
theorem range_galoisRestrictScalars (E : IntermediateField K Ω) : (rs E).range = E.fixingSubgroup := by
  ext g
  refine ⟨?_, fun h => ⟨E.fixingSubgroupEquiv ⟨g, h⟩, by ext; rfl⟩⟩
  rintro ⟨g, rfl⟩
  exact (E.fixingSubgroupEquiv.symm g).2
end
end ProPGrothendieck.MeasureValuedCocycles
