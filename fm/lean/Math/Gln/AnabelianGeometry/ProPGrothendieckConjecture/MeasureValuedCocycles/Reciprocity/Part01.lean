import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField UniqueFactorizationMonoid
open scoped Pointwise IntermediateField

open Classical in
private theorem exists_not_mem_dvd_mul_of_count_le {A : Type} [CommRing A] [IsDedekindDomain A] (P : Ideal A) [hP : P.IsMaximal] {q : A}
    (hq : q ≠ 0) : q ∈ P ^ (normalizedFactors (Ideal.span {q})).count P ∧
      ∀ M e, (normalizedFactors (Ideal.span {q})).count P ≤ M → e ∈ P ^ M → ∃ s ∉ P, q ∣ s * e := by
  obtain ⟨Q, h1, h2⟩ := Ideal.eq_prime_pow_mul_coprime (I := Ideal.span {q}) (by simpa using hq) P
  generalize (normalizedFactors (Ideal.span {q})).count P = c at h2 ⊢
  refine ⟨(Ideal.mul_le_inf (h2.le (Ideal.mem_span_singleton_self q))).1, fun M e hM he => ?_⟩
  obtain ⟨s, hs, hs'⟩ := SetLike.not_le_iff_exists.1
    (fun h : Q ≤ P => hP.ne_top (by rwa [sup_eq_left.2 h] at h1))
  refine ⟨s, hs', Ideal.mem_span_singleton.1 ?_⟩
  rw [h2, mul_comm s]
  exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right hM he) hs

private theorem exists_not_mem_dvd_mul_or_of_isDedekindDomain {A : Type} [CommRing A] [IsDedekindDomain A] (P : Ideal A) [hP : P.IsMaximal] (x y : A) :
    (∃ s ∉ P, x ∣ s * y) ∨ ∃ s ∉ P, y ∣ s * x := by
  classical
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
  by_cases hx : x = 0
  · exact Or.inr ⟨1, h1, by simp [hx]⟩
  by_cases hy : y = 0
  · exact Or.inl ⟨1, h1, by simp [hy]⟩
  exact (le_total _ _).imp (fun h => (exists_not_mem_dvd_mul_of_count_le P hx).2 _ _ h (exists_not_mem_dvd_mul_of_count_le P hy).1)
    (fun h => (exists_not_mem_dvd_mul_of_count_le P hy).2 _ _ h (exists_not_mem_dvd_mul_of_count_le P hx).1)

private theorem exists_not_mem_dvd_mul_or_algClosure (K : Type) {Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (w : Ideal (𝓞 Ω)) [w.IsMaximal] (x y : 𝓞 Ω) : (∃ s ∉ w, x ∣ s * y) ∨ ∃ s ∉ w, y ∣ s * x := by
  let E := K⟮(x : Ω), (y : Ω)⟯
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : NumberField E := NumberField.of_module_finite K E
  have hl : ∀ z : 𝓞 Ω, (z : Ω) ∈ E → ∃ z' : 𝓞 E, algebraMap (𝓞 E) (𝓞 Ω) z' = z := fun z hz =>
    ⟨⟨⟨z, hz⟩, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap E Ω).injective).1 z.2⟩, rfl⟩
  obtain ⟨x', hx⟩ := hl x (IntermediateField.subset_adjoin _ _ (by simp))
  obtain ⟨y', hy⟩ := hl y (IntermediateField.subset_adjoin _ _ (by simp))
  have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 E) w
  refine (exists_not_mem_dvd_mul_or_of_isDedekindDomain (w.comap (algebraMap (𝓞 E) (𝓞 Ω))) x' y').imp ?_ ?_ <;> rintro ⟨s, hs, h⟩ <;>
    exact ⟨_, hs, by simpa [hx, hy] using map_dvd (algebraMap (𝓞 E) (𝓞 Ω)) h⟩

private theorem exists_not_mem_prod_dvd_mul_pow_card {A : Type} [CommRing A] (w : Ideal A) [hw : w.IsPrime] (t : A) (R : Multiset A)
    (h : ∀ x ∈ R, ∃ s ∉ w, x ∣ s * t) : ∃ s ∉ w, R.prod ∣ s * t ^ R.card := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one w).1 hw.ne_top, by simp⟩
  | cons a R ih =>
    obtain ⟨s, hs, h1⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨s', hs', h2⟩ := h a (Multiset.mem_cons_self _ _)
    refine ⟨s' * s, fun hh => (hw.mem_or_mem hh).elim hs' hs, ?_⟩
    rw [Multiset.prod_cons, Multiset.card_cons]
    convert mul_dvd_mul h2 h1 using 1
    ring

section
variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

private theorem exists_integer_stabilizer_le_of_isOpen (H : Subgroup (Ω ≃ₐ[K] Ω)) (hH : IsOpen (H : Set (Ω ≃ₐ[K] Ω))) :
    ∃ θ : 𝓞 Ω, ∀ g : Ω ≃ₐ[K] Ω, g • θ = θ → g ∈ H := by
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 (hH.mem_nhds H.one_mem)
  have : NumberField E := NumberField.of_module_finite K E
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  obtain ⟨c, hc, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic α)).exists_integral_multiple
  refine ⟨algebraMap (𝓞 E) (𝓞 Ω) ⟨_, hi⟩, fun g hg => hs ?_⟩
  have h1 : g (c • (α : Ω)) = c • (α : Ω) := congrArg (fun z : 𝓞 Ω => (z : Ω)) hg
  rw [map_zsmul] at h1
  have h2 : g α = α := smul_right_injective Ω hc h1
  have h3 : E = K⟮(α : Ω)⟯ := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have h4 : E ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine h3.le.trans (IntermediateField.adjoin_simple_le_iff.2 ?_)
    rw [IntermediateField.mem_fixedField_iff]
    exact fun f hf => (Subgroup.zpowers_le.2 (show g ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) (α : Ω) from h2)) hf
  exact (IntermediateField.le_iff_le _ _).1 h4 (Subgroup.mem_zpowers g)

private theorem exists_conjugates_aeval_minpoly_eq_prod (β : 𝓞 Ω) : ∃ R : Multiset (𝓞 Ω), (∀ b ∈ R, ∃ τ : Ω ≃ₐ[K] Ω, τ • β = b) ∧
    ∀ a : 𝓞 Ω, Polynomial.aeval a (minpoly (𝓞 K) β) = (R.map (a - ·)).prod := by
  have hβ : IsIntegral (𝓞 K) β := Algebra.IsIntegral.isIntegral β
  have hβ' : IsIntegral K (β : Ω) := Algebra.IsIntegral.isIntegral _
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions K Ω hβ
  have h2 : ∀ b ∈ ((minpoly K (β : Ω)).map (algebraMap K Ω)).roots, ∃ τ : Ω ≃ₐ[K] Ω, τ β = b := fun b hb =>
    minpoly.exists_algEquiv_of_root' hβ'.isAlgebraic (Polynomial.mem_aroots.1 hb).2
  choose τ hτ using h2
  refine ⟨(((minpoly K (β : Ω)).map (algebraMap K Ω)).roots).attach.map fun b => τ b.1 b.2 • β, ?_, fun a => ?_⟩
  · intro b hb
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hb
    exact ⟨_, rfl⟩
  · apply FaithfulSMul.algebraMap_injective (𝓞 Ω) Ω
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap K, ← h1,
      ← Polynomial.eval_map_algebraMap,
      (Normal.splits inferInstance _).eval_eq_prod_roots_of_monic ((minpoly.monic hβ').map _),
      map_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.attach_map_val']
    refine congrArg _ (Multiset.map_congr rfl fun b _ => ?_)
    simp only [Function.comp, map_sub]
    exact congrArg _ (hτ b.1 b.2).symm
end

theorem reciprocity_lemma_one : GaloisSubgroupPrimeLemma := by
  intro p hp K Ω _ _ _ _ _ H hN hH
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := gal_comm K Ω
  obtain ⟨θ, hθ⟩ := exists_integer_stabilizer_le_of_isOpen K Ω H hH
  obtain ⟨R, hR, hf⟩ := exists_conjugates_aeval_minpoly_eq_prod K Ω (1 + p * θ)
  have hβ : IsIntegral (𝓞 K) (1 + p * θ) := Algebra.IsIntegral.isIntegral _
  set f := minpoly (𝓞 K) (1 + p * θ)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Ω)
  have hp0 : (p : 𝓞 Ω) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hsm : ∀ (τ : Ω ≃ₐ[K] Ω) (x : 𝓞 Ω), τ • (1 + p * x) = 1 + p * τ • x := fun τ x => by
    rw [smul_add, smul_one, smul_mul', ← map_natCast (algebraMap (𝓞 K) (𝓞 Ω)), smul_algebraMap]
  have hΔ : ∏ x ∈ R.toFinset.offDiag, (x.1 - x.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 (Finset.mem_offDiag.1 hx).2.2
  obtain ⟨δ, hδ, hδ'⟩ := (Algebra.IsIntegral.isIntegral (R := 𝓞 K) _).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hΔ)
  have hq : (p : 𝓞 K) * (p * δ) ^ R.card ≠ 0 := by
    have : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    positivity
  have h0 : ∀ q : Ideal (𝓞 K), q.IsMaximal → f.coeff 0 ∈ q → (p : 𝓞 K) ∉ q := by
    intro q hq hc hm
    obtain ⟨w, hw, rfl⟩ := gal_over K Ω q
    rw [Ideal.mem_comap] at hc hm
    rw [Polynomial.coeff_zero_eq_aeval_zero', hf] at hc
    rw [map_natCast] at hm
    obtain ⟨_, hb0, hb'⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hw.isPrime _).1 hc
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hb0
    obtain ⟨τ, rfl⟩ := hR b hb
    rw [zero_sub, neg_mem_iff, hsm] at hb'
    exact hw.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using w.sub_mem hb' (w.mul_mem_right (τ • θ) hm)))
  refine ⟨f, (normalizedFactors (Ideal.span {(p : 𝓞 K) * (p * δ) ^ R.card})).card, minpoly.monic hβ,
    minpoly.natDegree_pos hβ, idealCoprime_iff.2 ⟨?_, fun q hq h => h0 q hq ((Ideal.span_singleton_le_iff_mem _).1 h)⟩, ?_⟩
  · obtain ⟨v, hv, hv'⟩ := gal_place K p
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h => h0 v hv (h ▸ v.zero_mem) hv'
  intro e a w g hw hpw he ha hg hga
  have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w
  obtain ⟨s, hs, h1⟩ := (exists_not_mem_dvd_mul_of_count_le _ hq).2 _ e (Multiset.count_le_card _ _) he
  have hδ0 : algebraMap (𝓞 K) (𝓞 Ω) δ ≠ 0 := (map_ne_zero_iff _ hinj).2 hδ
  set t := algebraMap (𝓞 K) (𝓞 Ω) (p * δ) with ht
  have ht' : t = p * algebraMap (𝓞 K) (𝓞 Ω) δ := by rw [ht, map_mul, map_natCast]
  have h2 := map_dvd (algebraMap (𝓞 K) (𝓞 Ω)) h1
  rw [map_add, Polynomial.aeval_C, hf] at ha
  rw [map_mul, map_pow, map_natCast, ← ht, map_mul, eq_neg_of_add_eq_zero_right ha, mul_neg, dvd_neg] at h2
  obtain ⟨b, hb, u, hu, h3⟩ : ∃ b ∈ R, ∃ u ∉ w, t ∣ u * (a - b) := by
    by_contra hc
    obtain ⟨u, hu, h4⟩ := exists_not_mem_prod_dvd_mul_pow_card w t (R.map (a - ·)) fun x hx => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
      exact (exists_not_mem_dvd_mul_or_algClosure K w (a - b) t).resolve_right fun h => hc ⟨b, hb, h⟩
    have h5 := h2.trans (mul_dvd_mul_left _ h4)
    rw [Multiset.card_map, ← mul_assoc, mul_dvd_mul_iff_right (pow_ne_zero _ (ht' ▸ mul_ne_zero hp0 hδ0))] at h5
    exact (hw.isPrime.mem_or_mem (w.mem_of_dvd h5 hpw)).elim hs hu
  have hgu : g • u ∉ w := by rwa [← hg, Ideal.smul_mem_pointwise_smul_iff]
  have h4 : t ∣ g • u * (a - g • b) := by
    have := map_dvd (MulSemiringAction.toRingHom _ (𝓞 Ω) g) h3
    simpa only [MulSemiringAction.toRingHom_apply, smul_mul', smul_sub, hga, ht, smul_algebraMap] using this
  obtain ⟨τ, hτ⟩ := hR b hb
  have hgb : g • b ∈ R := by
    have h : Polynomial.aeval (g • b) f = 0 := by
      rw [← hτ, ← mul_smul]
      exact (Polynomial.aeval_algHom_apply (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 Ω) (g * τ)) _ f).trans
        (by rw [minpoly.aeval, map_zero])
    rw [hf, Multiset.prod_eq_zero_iff] at h
    obtain ⟨b', hb', h⟩ := Multiset.mem_map.1 h
    exact sub_eq_zero.1 h ▸ hb'
  have h5 : g • b = b := by
    by_contra hne
    have h6 : g • b - b ∣ algebraMap (𝓞 K) (𝓞 Ω) δ :=
      (Finset.dvd_prod_of_mem (fun x : 𝓞 Ω × 𝓞 Ω => x.1 - x.2) (a := (g • b, b))
        (Finset.mem_offDiag.2 ⟨Multiset.mem_toFinset.2 hgb, Multiset.mem_toFinset.2 hb, hne⟩)).trans hδ'
    have h7 : t ∣ u * g • u * (g • b - b) := by
      convert dvd_sub (h3.mul_left (g • u)) (h4.mul_left u) using 1
      ring
    have h8 := h7.trans (mul_dvd_mul_left _ h6)
    rw [ht', mul_dvd_mul_iff_right hδ0] at h8
    exact (hw.isPrime.mem_or_mem (w.mem_of_dvd h8 hpw)).elim hu hgu
  rw [← hτ, hsm, hsm, add_right_inj, mul_right_inj' hp0] at h5
  have h9 := hN.conj_mem _ (hθ (τ⁻¹ * g * τ) (by rw [mul_smul, mul_smul, h5, inv_smul_smul])) τ
  simpa [mul_assoc] using h9

end ProPGrothendieck.MeasureValuedCocycles
