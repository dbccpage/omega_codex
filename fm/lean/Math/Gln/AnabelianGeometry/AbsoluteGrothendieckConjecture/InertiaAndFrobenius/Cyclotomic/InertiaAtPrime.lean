import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.FrobeniusLift
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

theorem norm_prime_padicAlgCl_lt_one₂ (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [show (((p : ℚ_[p])) : PadicAlgCl p) = (p : PadicAlgCl p) from map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p] at h
  rw [h]; exact Padic.norm_p_lt_one

theorem exists_isPrime_ringOfIntegers_mem (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ (p : 𝓞 K) ∈ Q := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  obtain ⟨Q, -, h1, h2⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 K) (Ideal.span {(p : ℤ)}) ⊥
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1
          (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]; exact bot_le)
  refine ⟨Q, h1, ?_⟩
  have h3 : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K)) := h2 ▸ Ideal.mem_span_singleton_self _
  simpa using h3

theorem sub_mem_of_pow_prime_pow_eq {R : Type} [CommRing R] (Q : Ideal R) (hQ : Q.IsPrime) {p : ℕ} (hp : p.Prime) (h : (p : R) ∈ Q)
    (e : ℕ) (x y : R) (hxy : x ^ p ^ e = y ^ p ^ e) : x - y ∈ Q := by
  have := Fact.mk hp
  have : CharP (R ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact h)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 ?_
  rw [map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, hxy, sub_self]

theorem exists_inertia_aut_rootsOfUnity_eq_pow (K : Type) [Field K] [NumberField K] (M a p e : ℕ) [NeZero M] [IsCyclotomicExtension {M} ℚ K]
    (hp : p.Prime) (ha : a.Coprime M) (he : a * p ^ e ≡ p ^ e [MOD M]) (Q : Ideal (𝓞 K)) (hQ : Q.IsPrime)
    (h : (p : 𝓞 K) ∈ Q) : ∃ s : K ≃ₐ[ℚ] K, (∀ z : K, z ^ M = 1 → s z = z ^ a) ∧ ∀ c : 𝓞 K, s • c - c ∈ Q := by
  let s := (IsCyclotomicExtension.Rat.galEquivZMod M K).symm (ZMod.unitOfCoprime a ha)
  have h1 : ∀ z : K, z ^ M = 1 → s z = z ^ a := fun z hz => by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq M K s hz, MulEquiv.apply_symm_apply,
      ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod a hz]
  refine ⟨s, h1, fun c => ?_⟩
  have hz := IsCyclotomicExtension.zeta_spec M ℚ K
  have h2 : hz.toInteger ^ M = 1 := hz.toInteger_isPrimitiveRoot.pow_eq_one
  have h3 : s • hz.toInteger = hz.toInteger ^ a :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K (by rw [map_pow]; exact h1 _ hz.pow_eq_one)
  have h4 : c ∈ Algebra.adjoin ℤ {hz.toInteger} := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz]; trivial
  induction h4 using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx, h3]
    refine sub_mem_of_pow_prime_pow_eq Q hQ hp h e _ _ ?_
    rw [← pow_mul, pow_eq_pow_mod _ h2, he, ← pow_eq_pow_mod _ h2]
  | algebraMap r =>
    have h5 : s • algebraMap ℤ (𝓞 K) r = algebraMap ℤ (𝓞 K) r := map_intCast (MulSemiringAction.toRingHom _ (𝓞 K) s) r
    rw [h5, sub_self]; exact Q.zero_mem
  | add x y _ _ hx hy =>
    rw [smul_add, add_sub_add_comm]; exact Q.add_mem hx hy
  | mul x y _ _ hx hy =>
    have : s • (x * y) - x * y = (s • x - x) * s • y + x * (s • y - y) := by rw [smul_mul']; ring
    rw [this]; exact Q.add_mem (Q.mul_mem_right _ hx) (Q.mul_mem_left _ hy)

theorem exists_inertia_elem_rootsOfUnity_eq_pow (A : Type) [Field A] [CharZero A] [IsAlgClosure ℚ A] (M a p e : ℕ) [Fact p.Prime] (hM : M ≠ 0)
    (ha : a.Coprime M) (he : a * p ^ e ≡ p ^ e [MOD M]) :
    ∃ (j : A →+* PadicAlgCl p) (σ : A ≃ₐ[ℚ] A), actsAsResiduePow 1 j σ ∧ ∀ z : A, z ^ M = 1 → σ z = z ^ a := by
  have := NeZero.mk hM
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have hp : p.Prime := Fact.out
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A M
  let N := IntermediateField.adjoin ℚ {μ}
  have : IsCyclotomicExtension {M} ℚ N := hμ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField N := IsCyclotomicExtension.numberField {M} ℚ N
  have g1 : IsGalois ℚ N := IsCyclotomicExtension.isGalois {M} ℚ N
  have g2 : FiniteDimensional ℚ N := inferInstance
  obtain ⟨Q, hQ, h⟩ := exists_isPrime_ringOfIntegers_mem N p hp
  obtain ⟨s, h1, h2⟩ := exists_inertia_aut_rootsOfUnity_eq_pow N M a p e hp ha he Q hQ h
  obtain ⟨j, σ, h3, h4, -⟩ := @frobeniusPowerExtends_holds ℚ A (PadicAlgCl p) _ _ _ _ _ _ _ _ _ p hp (norm_prime_padicAlgCl_lt_one₂ p) N g2 g1 Q hQ h 0 s
    (fun c => by rw [pow_zero, pow_one]; exact h2 c)
  refine ⟨j, σ, by simpa using h3, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hz
  let m : N := ⟨μ, IntermediateField.mem_adjoin_simple_self ℚ μ⟩
  have h5 : σ μ = μ ^ a := by
    exact (h4 m).trans (congrArg Subtype.val (h1 m (Subtype.ext hμ.pow_eq_one)))
  rw [map_pow, h5, pow_right_comm]

end AbsoluteGrothendieck.FrobeniusInertiaGalois
