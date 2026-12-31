import Mathlib
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.r15_3

theorem exists_extend {T R L : Type} [CommRing T] [CommRing R] [Algebra T R] [Field L] [IsAlgClosed L]
    (hR : Function.Injective (algebraMap T R)) (f : T →+* L) :
    ∃ Ψ : integralClosure T R →+* L, ∀ t, Ψ (algebraMap T (integralClosure T R) t) = f t := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal (integralClosure T R)) (by
      intro t ht
      have : algebraMap T R t = 0 := congrArg Subtype.val (Ideal.mem_bot.1 ht)
      rw [(injective_iff_map_eq_zero _).1 hR t this]
      exact zero_mem _)
  have : Q.LiesOver (RingHom.ker f) := ⟨hc.symm⟩
  letI : Algebra (T ⧸ RingHom.ker f) L := (RingHom.kerLift f).toAlgebra
  have h1 : Function.Injective (algebraMap (T ⧸ RingHom.ker f) L) := RingHom.kerLift_injective f
  have : FaithfulSMul (T ⧸ RingHom.ker f) L := (faithfulSMul_iff_algebraMap_injective _ _).2 h1
  have : FaithfulSMul (T ⧸ RingHom.ker f) (integralClosure T R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (by
      rw [injective_iff_map_eq_zero]
      intro t
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      intro h
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.eq_zero_iff_mem] at h
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hc]
      exact h)
  have : Algebra.IsIntegral (T ⧸ RingHom.ker f) (integralClosure T R ⧸ Q) := inferInstance
  have : Module.IsTorsionFree (T ⧸ RingHom.ker f) (integralClosure T R ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 ((faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance)
  have : Module.IsTorsionFree (T ⧸ RingHom.ker f) L := Module.isTorsionFree_iff_algebraMap_injective.2 h1
  have : Algebra.IsAlgebraic (T ⧸ RingHom.ker f) (integralClosure T R ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let φ : (integralClosure T R ⧸ Q) →ₐ[T ⧸ RingHom.ker f] L := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun t => ?_⟩
  have := φ.commutes (Ideal.Quotient.mk _ t)
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at this
  exact this

theorem eq_zero_of_integral {O A B : Type} [CommRing O] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (f : O →+* A) (Φ : A →+* B) (hΦ : Function.Injective (Φ.comp f)) {z : A}
    (hz : f.IsIntegralElem z) (h0 : Φ z = 0) : z = 0 := by
  by_contra hne
  have : Nontrivial O := (Φ.comp f).domain_nontrivial
  obtain ⟨q, hq, hev⟩ := hz
  obtain ⟨r, e, hr⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq.ne_zero 0
  rw [e, map_zero, sub_zero, eval₂_mul, eval₂_X_pow, mul_eq_zero] at hev
  have h1 : eval₂ f z r = 0 := hev.resolve_left (pow_ne_zero _ hne)
  have h2 := congrArg Φ h1
  rw [hom_eval₂, h0, eval₂_at_zero, map_zero Φ] at h2
  exact hr (by rw [map_zero, sub_zero, X_dvd_iff]; exact (injective_iff_map_eq_zero _).1 hΦ _ h2)

theorem integralElem_of_pow {O A : Type} [CommRing O] [CommRing A] (f : O →+* A) {z : A} {n : ℕ} (hn : 0 < n)
    (h : f.IsIntegralElem (z ^ n)) : f.IsIntegralElem z := by
  letI := f.toAlgebra
  exact IsIntegral.of_pow (R := O) hn h

theorem integralElem_pow_sub_one {O A : Type} [CommRing O] [CommRing A] (f : O →+* A) {z : A}
    (h : f.IsIntegralElem z) (n : ℕ) : f.IsIntegralElem (z ^ n - 1) := by
  letI := f.toAlgebra
  exact (IsIntegral.pow (R := O) h n).sub isIntegral_one

theorem integralElem_map {O A B : Type} [CommRing O] [CommRing A] [CommRing B] (f : O →+* A) (g : A →+* B) {z : A}
    (h : f.IsIntegralElem z) : (g.comp f).IsIntegralElem (g z) := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, by rw [← hom_eval₂, e, map_zero]⟩

theorem integralElem_tower {O A B : Type} [CommRing O] [CommRing A] [CommRing B] (f : O →+* A) (g : A →+* B) {z : B}
    (h : (g.comp f).IsIntegralElem z) : g.IsIntegralElem z := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q.map f, hq.map f, by rw [eval₂_map, e]⟩

end ArtinGaloisProofs.r15_3
