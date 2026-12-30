import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_padicComplex_lt_one₄ : ‖(p : ℂ_[p])‖ < 1 := by
  have := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  have h2 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  rw [← this] at h2
  simpa using h2

theorem ap_le {K : Type} [Field K] (σ : K →+* ℂ_[p]) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  obtain ⟨P, hP, h⟩ := map_isIntegral_int σ x.isIntegral_coe
  let v : Valuation ℂ_[p] NNReal := NormedField.valuation
  have h2 : IsIntegral v.integer (σ x) := ⟨P.map (Int.castRingHom _), hP.map _, by
    rw [Polynomial.eval₂_map, RingHom.ext_int ((algebraMap v.integer ℂ_[p]).comp (Int.castRingHom _)) (Int.castRingHom _)]; exact h⟩
  have := (Valuation.integer.integers v).mem_of_integral h2
  exact_mod_cast this

theorem ap_one {K : Type} [Field K] (σ : K →+* ℂ_[p]) (x y : 𝓞 K) (h : x + p * y = 1) : ‖σ x‖ = 1 := by
  have h1 : σ x + p * σ y = 1 := by
    have := congrArg (fun z : 𝓞 K => σ (z : K)) h
    simpa using this
  have h2 : ‖(p : ℂ_[p]) * σ y‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_prime_padicComplex_lt_one₄ (ap_le σ y)
  have h3 := IsUltrametricDist.norm_add_le_max (σ x) (p * σ y)
  rw [h1, norm_one] at h3
  rcases le_max_iff.1 h3 with h4 | h4
  · exact le_antisymm (ap_le σ x) h4
  · exact absurd h4 (not_le.2 h2)

theorem coprime_span_singleton_iff_norm_embedding_eq_one {K : Type} [Field K] [NumberField K] (x : 𝓞 K) : IsNonzeroCoprimeIdeal p (Ideal.span {x}) ↔ ∀ σ : K →+* ℂ_[p], ‖σ x‖ = 1 := by
  constructor
  · rintro ⟨-, h⟩ σ
    obtain ⟨a, b, hab⟩ := (Ideal.isCoprime_span_singleton_iff _ _).1 (Ideal.isCoprime_iff_sup_eq.2 h)
    have h1 := ap_one σ (a * x) b (by rw [← hab]; ring)
    have h2 : ‖σ a‖ * ‖σ x‖ = 1 := by rw [← norm_mul, ← map_mul]; exact h1
    have h3 := ap_le σ a
    have h4 := ap_le σ x
    nlinarith [norm_nonneg (σ a), norm_nonneg (σ x)]
  · intro h
    have h1 : ‖((Algebra.norm ℤ x : ℤ) : ℂ_[p])‖ = 1 := by
      have := Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (x : K)
      rw [← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast] at this
      rw [this, norm_prod]
      exact Finset.prod_eq_one fun σ _ => h σ.toRingHom
    have h2 : ¬ (p : ℤ) ∣ Algebra.norm ℤ x := by
      rintro ⟨k, hk⟩
      rw [hk, Int.cast_mul, norm_mul, Int.cast_natCast] at h1
      exact absurd h1 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_prime_padicComplex_lt_one₄ (IsUltrametricDist.norm_intCast_le_one _ _)).ne
    have h3 : Nat.Coprime (Ideal.absNorm (Ideal.span {x})) p := by
      rw [Ideal.absNorm_span_singleton, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]
      exact fun h => h2 (Int.natCast_dvd.2 h)
    refine ⟨?_, ?_⟩
    · intro h0
      rw [Ideal.span_singleton_eq_bot] at h0
      apply h2
      rw [h0, Algebra.norm_zero]; exact dvd_zero _
    · obtain ⟨a, b, hab⟩ := Nat.Coprime.cast (R := 𝓞 K) h3
      rw [Ideal.eq_top_iff_one, ← hab]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem padicLog_one {lg : ℂ_[p] → ℂ_[p]} (h : IsPadicLogOnNormOne lg) : lg 1 = 0 := by
  have := h.1 1 1 norm_one norm_one
  simpa using this

theorem padicLog_prod {lg : ℂ_[p] → ℂ_[p]} (h : IsPadicLogOnNormOne lg) {ι : Type} (s : Finset ι) (u : ι → ℂ_[p]) (hu : ∀ i, ‖u i‖ = 1) :
    lg (∏ i ∈ s, u i) = ∑ i ∈ s, lg (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicLog_one h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, h.1 _ _ (hu a) (by rw [norm_prod]; simp [hu]), ih]

theorem padicLog_zpow {lg : ℂ_[p] → ℂ_[p]} (h : IsPadicLogOnNormOne lg) (u : ℂ_[p]) (hu : ‖u‖ = 1) (n : ℤ) : lg (u ^ n) = n * lg u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have key : ∀ m : ℤ, lg (u ^ (m + 1)) = lg (u ^ m) + lg u := fun m => by
    rw [zpow_add_one₀ h0, h.1 _ _ (by simp [norm_zpow, hu]) hu]
  induction n using Int.induction_on with
  | zero => simpa using padicLog_one h
  | succ n ih => rw [key, ih]; push_cast; ring
  | pred n ih =>
    have := key (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢
    linear_combination -this

theorem sum_padicLog_intNorm_eq_sum_padicLog {lg : ℂ_[p] → ℂ_[p]} (h : IsPadicLogOnNormOne lg) (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (b : (K →+* ℂ_[p]) → ℂ_[p]) (x : 𝓞 E) (hx : IsNonzeroCoprimeIdeal p (Ideal.span {x})) : IsNonzeroCoprimeIdeal p (Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 E) x}) ∧
    ∑ σ, b σ * lg (σ (Algebra.intNorm (𝓞 K) (𝓞 E) x : 𝓞 K)) = ∑ τ : E →+* ℂ_[p], b (τ.comp (algebraMap K E)) * lg (τ x) := by
  classical
  rw [coprime_span_singleton_iff_norm_embedding_eq_one] at hx
  have key : ∀ σ : K →+* ℂ_[p], σ (Algebra.intNorm (𝓞 K) (𝓞 E) x : 𝓞 K) =
      ∏ τ ∈ Finset.univ.filter (fun τ : E →+* ℂ_[p] => τ.comp (algebraMap K E) = σ), τ x := fun σ => by
    letI := σ.toAlgebra
    have h1 := Algebra.norm_eq_prod_embeddings K ℂ_[p] (x : E)
    have h2 := Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) x
    refine (congrArg σ h2).trans (h1.trans ?_)
    refine Finset.prod_bij (fun τ _ => τ.toRingHom) (fun τ _ => ?_) (fun τ _ τ' _ e => AlgHom.coe_ringHom_injective e) (fun τ hτ => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext y; exact τ.commutes y
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact ⟨⟨τ, fun y => RingHom.congr_fun hτ y⟩, Finset.mem_univ _, rfl⟩
  refine ⟨(coprime_span_singleton_iff_norm_embedding_eq_one _).2 fun σ => by rw [key, norm_prod]; simp [hx], ?_⟩
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun τ : E →+* ℂ_[p] => τ.comp (algebraMap K E))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [key, padicLog_prod h _ _ hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [(Finset.mem_filter.1 hτ).2]

section
variable {K : Type} [Field K] [NumberField K]
theorem idealExtension_mul {A : Type} [CommGroup A] (d : Ideal (𝓞 K) → A) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    om d (I * J) = om d I * om d J := by
  unfold om
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

theorem idealExtension_top {A : Type} [CommGroup A] (d : Ideal (𝓞 K) → A) : om d ⊤ = 1 := by
  unfold om
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]; simp

omit [Fact p.Prime] in
theorem idealExtension_congr_of_coprime {A : Type} [CommGroup A] (d d' : Ideal (𝓞 K) → A) (h : ∀ q : Ideal (𝓞 K), q.IsMaximal → (p : 𝓞 K) ∉ q → d q = d' q)
    (I : Ideal (𝓞 K)) (hI : IsNonzeroCoprimeIdeal p I) : om d I = om d' I := by
  unfold om
  congr 1
  refine Multiset.map_congr rfl fun q hq => ?_
  have h1 := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
  have h2 := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
  have h3 : q.IsMaximal := (Ideal.isPrime_of_prime h1).isMaximal h1.ne_zero
  refine h q h3 fun hp => h3.ne_top (top_le_iff.1 ?_)
  rw [← hI.2]
  exact sup_le h2 ((Ideal.span_singleton_le_iff_mem _).2 hp)

theorem toAdd_idealExtension_linear (c : ℂ_[p]) (d d' : Ideal (𝓞 K) → Multiplicative ℂ_[p]) (I : Ideal (𝓞 K)) :
    (om (fun q => ofAdd (c * (d q).toAdd + (d' q).toAdd)) I).toAdd = c * (om d I).toAdd + (om d' I).toAdd := by
  unfold om
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, toAdd_mul, ih, toAdd_ofAdd]; ring
end

private theorem ap_cont {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] :
    Continuous (L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)) := inferInstanceAs (FiniteDimensional K ↥(L ⊔ E))
  refine ⟨IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E), Module.Finite.of_restrictScalars_finite K _ _, fun g hg => hs ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x ((le_sup_right : E ≤ L ⊔ E) hx)

theorem ap_fld (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : Subgroup (Ω ≃ₐ[ℚ] Ω)) (hU : IsOpen (U : Set (Ω ≃ₐ[ℚ] Ω))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra K Ω), IsGalois ℚ K ∧ IsTotallyComplex K ∧
      (∀ g : Ω ≃ₐ[ℚ] Ω, (∀ x, g (algebraMap K Ω x) = algebraMap K Ω x) → g ∈ U) ∧ Continuous fun g : Ω ≃ₐ[K] Ω => g.restrictScalars ℚ := by
  haveI := IsAlgClosure.isAlgClosed ℚ (K := Ω)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Ω)
  have ho := hU.inter (stabilizer_isOpen_of_isIntegral (K := ℚ) i)
  obtain ⟨L, h1, h2, h3⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Ω _).1 (ho.mem_nhds ⟨U.one_mem, one_smul _ i⟩)
  have hiL : i ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun g => (h3 g.2).2
  have : NumberField L := NumberField.of_module_finite ℚ L
  refine ⟨L, inferInstance, this, inferInstance, isGalois_iff.2 ⟨inferInstance, h2⟩, ⟨fun v => ?_⟩, fun g hg => (h3 (by
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]; exact fun x hx => hg ⟨x, hx⟩)).1, ap_cont L⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  have h1 : (-1 : L) = ⟨i, hiL⟩ * ⟨i, hiL⟩ := Subtype.ext hi
  have h2 := congrArg (InfinitePlace.embedding_of_isReal hv) h1
  rw [map_neg, map_one, map_mul] at h2
  nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv ⟨i, hiL⟩)]
end ProPGrothendieck.MeasureValuedCocycles
