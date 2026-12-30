import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise

theorem rootOfUnity_eq_of_sub_mem_prime {R : Type} [CommRing R] [IsDomain R] {q : Ideal R} (hq : q.IsPrime) {m : ℕ} (h0 : m ≠ 0) (hm : (m : R) ∉ q) {z w : R} (hz : z ^ m = 1) (hw : w ^ m = 1)
    (h : z - w ∈ q) : z = w := by
  by_contra e
  have h1 := geom_sum₂_mul z w m
  rw [hz, hw, sub_self, mul_eq_zero, sub_eq_zero] at h1
  have h2 := congrArg (Ideal.Quotient.mk q) (h1.resolve_right e)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, map_zero] at h2
  have h3 : Ideal.Quotient.mk q (m * (w ^ (m - 1) * w)) = 0 := by
    rw [← mul_assoc, map_mul, map_mul, map_pow, map_natCast, h2, zero_mul]
  rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), hw, mul_one] at h3
  exact hm (Ideal.Quotient.eq_zero_iff_mem.1 h3)

theorem exists_ringOfIntegers_coe_eq_rootOfUnity {Ω : Type} [Field Ω] {m : ℕ} (h0 : m ≠ 0) {z : Ω} (hz : z ^ m = 1) : ∃ y : 𝓞 Ω, (y : Ω) = z ∧ y ^ m = 1 :=
  ⟨⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero h0) (hz ▸ isIntegral_one)⟩, rfl, RingOfIntegers.ext ((map_pow (algebraMap (𝓞 Ω) Ω) _ m).trans hz)⟩

theorem frobenius_rootOfUnity_eq_pow_absNorm {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {g : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} (hq : q.IsMaximal) (h : IsFrobeniusElementAt g q) {m : ℕ} (h0 : m ≠ 0)
    (hm : (m : 𝓞 Ω) ∉ q) {z : Ω} (hz : z ^ m = 1) : g z = z ^ Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) := by
  obtain ⟨y, rfl, hy⟩ := exists_ringOfIntegers_coe_eq_rootOfUnity h0 hz
  have := rootOfUnity_eq_of_sub_mem_prime hq.isPrime h0 hm (by rw [← smul_pow', hy, smul_one]) (by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]) (h y)
  exact (congrArg (algebraMap (𝓞 Ω) Ω) this).trans (map_pow _ _ _)

theorem norm_nonneg_of_isTotallyComplex {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (x : K) : 0 ≤ Algebra.norm ℚ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h1 : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ φ : K →+* ℂ, φ x := by
    have := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [eq_ratCast] at this
    rw [this]
    exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ => rfl).symm
  have h0 : ∀ φ : K →+* ℂ, (‖φ x‖ : ℂ) ≠ 0 := fun φ => by simpa using hx
  have h2 : ∏ φ : K →+* ℂ, φ x / ‖φ x‖ = 1 := by
    refine Finset.prod_involution (fun φ _ => ComplexEmbedding.conjugate φ) (fun φ _ => ?_) (fun φ _ _ e => ?_) (fun _ _ => Finset.mem_univ _) fun φ _ => star_star φ
    · rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, div_mul_div_comm, Complex.mul_conj', ← sq, div_self (pow_ne_zero _ (h0 φ))]
    · exact IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 e)
  rw [Finset.prod_div_distrib, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun φ _ => h0 φ), ← h1] at h2
  have h3 : ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ φ : K →+* ℂ, ‖φ x‖ := by exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ (Algebra.norm ℚ x : ℚ) := h3 ▸ Finset.prod_nonneg fun _ _ => norm_nonneg _
  exact_mod_cast h4

theorem absNorm_span_modEq_one_of_dvd_sub_one {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {m : ℕ} {ν : 𝓞 K} (h : (m : 𝓞 K) ∣ ν - 1) :
    Ideal.absNorm (Ideal.span {ν}) ≡ 1 [MOD m] := by
  classical
  obtain ⟨y, hy⟩ := h
  have h0 : 0 ≤ Algebra.norm ℤ ν := by
    have := norm_nonneg_of_isTotallyComplex (ν : K)
    rw [← Algebra.coe_norm_int] at this
    exact_mod_cast this
  rw [Ideal.absNorm_span_singleton, ← ZMod.natCast_eq_natCast_iff, ← Int.cast_natCast, Int.natAbs_of_nonneg h0, Algebra.norm_eq_matrix_det (RingOfIntegers.basis K),
    eq_add_of_sub_eq hy, ← eq_intCast (Int.castRingHom (ZMod m)), RingHom.map_det, map_add, map_mul, map_natCast, map_one, map_add, map_mul, map_natCast, map_one,
    ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod m)]
  simp

theorem cyclotomic_frobenius_of_frobenius_elements : FrobeniusElementProperties → TotallyComplexAbelianGroupLemma := by
  intro hF K Ω _ _ _ _ _ _ A _ m ψ h0 hψ
  obtain ⟨d, hd⟩ := ((hF K Ω).2 A m ψ).2 fun q hq hm g hg => hψ g fun z hz => by
    obtain ⟨y, rfl, hy⟩ := exists_ringOfIntegers_coe_eq_rootOfUnity h0 hz
    exact congrArg (fun x : 𝓞 Ω => (x : Ω)) (rootOfUnity_eq_of_sub_mem_prime hq.isPrime h0 hm (by rw [← smul_pow', hy, smul_one]) hy (hg y))
  have key : ∀ I : Ideal (𝓞 K), IsNonzeroCoprimeIdeal m I → ∃ g, ψ g = om d I ∧ ∀ z : Ω, z ^ m = 1 → g z = z ^ Ideal.absNorm I := fun I hI => by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI.1
    | h₂ x hx => exact ⟨1, by rw [Ideal.isUnit_iff.1 hx, idealExtension_top₂, map_one], fun z _ => by simp [Ideal.isUnit_iff.1 hx]⟩
    | h₃ a v ha hv ih =>
      obtain ⟨g, h1, h2⟩ := ih (idealCoprime_mul_iff.1 hI).2
      have hm := (Ideal.isPrime_of_prime hv).isMaximal hv.ne_zero
      obtain ⟨q, hq, rfl⟩ := gal_over K Ω v
      have h3 : (m : 𝓞 Ω) ∉ q := by simpa [Ideal.mem_comap] using (idealCoprime_iff_notMem_of_isMaximal hm).1 (idealCoprime_mul_iff.1 hI).1
      obtain ⟨φ, hφ⟩ := (hF K Ω).1 q hq
      refine ⟨φ * g, by rw [map_mul, h1, idealExtension_mul₂ d hv.ne_zero ha, om_of_isMaximal d hm, hd φ q hq h3 hφ], fun z hz => ?_⟩
      rw [AlgEquiv.mul_apply, h2 z hz, map_pow, frobenius_rootOfUnity_eq_pow_absNorm hq hφ h0 h3 hz, map_mul, pow_mul]
  refine ⟨d, hd, fun ν hν h => ?_⟩
  obtain ⟨g, h1, h2⟩ := key _ (idealCoprime_span_of_dvd_sub_one hν h)
  rw [← h1]
  refine hψ g fun z hz => ?_
  rw [h2 z hz, pow_eq_pow_mod _ hz, absNorm_span_modEq_one_of_dvd_sub_one h, ← pow_eq_pow_mod _ hz, pow_one]
end ProPGrothendieck.MeasureValuedCocycles
