import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
open NumberField Polynomial
open scoped Pointwise

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem aut_smul_algebraMap_ringOfIntegers (σ : E ≃ₐ[F] E) (x : 𝓞 F) :
    σ • algebraMap (𝓞 F) (𝓞 E) x = algebraMap (𝓞 F) (𝓞 E) x := by
  apply RingOfIntegers.ext
  show σ (algebraMap F E (x : F)) = algebraMap F E (x : F)
  exact σ.commutes _

theorem rootOfUnity_eq_one_of_sub_one_mem {M : ℕ} (R : Ideal (𝓞 F)) (hMR : (M : 𝓞 F) ∉ R) (w : 𝓞 F)
    (hw : w ^ M = 1) (h1 : w - 1 ∈ R) : w = 1 := by
  by_contra hne
  have hs : (∑ k ∈ Finset.range M, w ^ k) = 0 := by
    have h := geom_sum_mul w M
    rw [hw, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hq : Ideal.Quotient.mk R w = 1 := by
    rw [← map_one (Ideal.Quotient.mk R)]
    exact Ideal.Quotient.eq.mpr h1
  apply hMR
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have := congrArg (Ideal.Quotient.mk R) hs
  simpa [map_sum, hq] using this

theorem smul_root_eq_of_smul_prime_eq {M : ℕ} (hM : 0 < M) {z : 𝓞 F} (hz : IsPrimitiveRoot z M) {u b : 𝓞 F}
    {a : 𝓞 E} (ha : a ^ M = algebraMap (𝓞 F) (𝓞 E) u) (R : Ideal (𝓞 F))
    (hMR : (M : 𝓞 F) ∉ R) (huR : u ∉ R) (hb : u - b ^ M ∈ R)
    (Q : Ideal (𝓞 E)) [hQp : Q.IsPrime] (hQ : Q.under (𝓞 F) = R) (σ : E ≃ₐ[F] E)
    (hσ : σ • Q = Q) : σ • a = a := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E)
  have hzE : IsPrimitiveRoot (algebraMap (𝓞 F) (𝓞 E) z) M := hz.map_of_injective hinj
  have hprod := X_pow_sub_C_eq_prod hzE hM
    (show (algebraMap (𝓞 F) (𝓞 E) b) ^ M = algebraMap (𝓞 F) (𝓞 E) (b ^ M) by simp)
  have hev := congrArg (Polynomial.eval a) hprod
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at hev
  have h1 : a ^ M - algebraMap (𝓞 F) (𝓞 E) (b ^ M) ∈ Q := by
    rw [ha, ← map_sub]
    rw [← hQ] at hb
    exact Ideal.mem_comap.mp hb
  rw [hev] at h1
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h1
  set c := algebraMap (𝓞 F) (𝓞 E) z ^ i * algebraMap (𝓞 F) (𝓞 E) b with hc
  have hc' : c = algebraMap (𝓞 F) (𝓞 E) (z ^ i * b) := by simp [hc]
  have h2 : σ • (a - c) ∈ Q := by
    rw [← hσ]; exact Ideal.smul_mem_pointwise_smul σ _ Q hi
  rw [smul_sub, hc', aut_smul_algebraMap_ringOfIntegers] at h2
  rw [hc'] at hi
  have hpow : (σ • a) ^ M = a ^ M := by
    rw [← smul_pow', ha, aut_smul_algebraMap_ringOfIntegers]
  have hmem : σ • a ∈ nthRoots M (a ^ M) := (mem_nthRoots hM).mpr hpow
  rw [hzE.nthRoots_eq rfl] at hmem
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  have h3 : (algebraMap (𝓞 F) (𝓞 E) (z ^ j - 1)) * a ∈ Q := by
    have := Q.sub_mem h2 hi
    rw [← hj] at this
    convert this using 1
    simp only [map_sub, map_pow, map_one]
    ring
  rcases hQp.mem_or_mem h3 with h4 | h4
  · have h5 : z ^ j - 1 ∈ R := by rw [← hQ]; exact Ideal.mem_comap.mpr h4
    have h6 := rootOfUnity_eq_one_of_sub_one_mem R hMR (z ^ j) (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]) h5
    rw [← hj, ← map_pow, h6, map_one, one_mul]
  · exfalso
    apply huR
    rw [← hQ]
    rw [Ideal.mem_comap, ← ha]
    exact Q.pow_mem_of_mem h4 M hM

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
