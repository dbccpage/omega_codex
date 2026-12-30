import Gln.ForMathlib.CommutativeAlgebra.Generators
import Gln.ForMathlib.Curve.Extension.Integral

open Polynomial

theorem IsIntegral.map_of_forall_isIntegral {S A R B : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [CommRing R] [CommRing B] [Algebra R B] {a : A}
    (ha : IsIntegral S a) (φ : A →+* B)
    (base : ∀ s, IsIntegral R (φ (algebraMap S A s))) : IsIntegral R (φ a) :=
  isIntegral_trans _ <| ha.map_of_comp_eq
    ((φ.comp (algebraMap S A)).codRestrict (integralClosure R B) base) φ rfl

theorem IsIntegral.map_of_generators {R A B E : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing E] [Algebra R B] [Algebra A E] {s : Set B} {b : B}
    (hb : IsIntegral (Algebra.adjoin R s) b) (f : B →+* E)
    (constants : ∀ c, IsIntegral A (f (algebraMap R B c)))
    (generators : ∀ a ∈ s, IsIntegral A (f a)) : IsIntegral A (f b) :=
  hb.map_of_forall_isIntegral f fun c ↦
    f.apply_mem_of_mem_adjoin (S := integralClosure A E) c.2 constants generators

theorem IsIntegral.adjoin_tower_top {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] {s : Set B} {b : B}
    (hb : IsIntegral (Algebra.adjoin R s) b) : IsIntegral (Algebra.adjoin A s) b := by
  have le : Algebra.adjoin R s ≤ (Algebra.adjoin A s).restrictScalars R :=
    Algebra.adjoin_le Algebra.subset_adjoin
  exact hb.map_of_comp_eq (Subalgebra.inclusion le).toRingHom (RingHom.id B) rfl

theorem isIntegral_adjoin_range_comp_iff {R A B ι : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (injective : Function.Injective f) {t : ι → A}
    {a : A} : IsIntegral (Algebra.adjoin R (.range (f ∘ t))) (f a) ↔
      IsIntegral (Algebra.adjoin R (.range t)) a := by
  let S := Algebra.adjoin R (.range t)
  let e := S.equivMapOfInjective f injective
  let := (f.toRingHom.comp (algebraMap S A)).toAlgebra
  rw [Set.range_comp, ← AlgHom.map_adjoin, ← e.toRingEquiv.isIntegral_iff rfl]
  exact isIntegral_algHom_iff (R := S) ⟨f.toRingHom, fun _ ↦ rfl⟩ injective

theorem Polynomial.eval₂_eq_zero_of_isRoot_scaleRoots {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] {p : Polynomial R} {a b : R} (root : (p.scaleRoots b).IsRoot a) (φ : R →+* S)
    (ne : φ b ≠ 0) {q : S} (eq : φ a = φ b * q) : p.eval₂ φ q = 0 := by
  have product : φ b ^ p.natDegree * p.eval₂ φ q = 0 := by
    rw [← Polynomial.scaleRoots_eval₂_mul, ← eq, Polynomial.eval₂_at_apply, root.eq_zero, map_zero]
  exact (mul_eq_zero.1 product).resolve_left (pow_ne_zero _ ne)

theorem isIntegrallyClosed_iff_dvd {R : Type*} [CommRing R] [IsDomain R] :
    IsIntegrallyClosed R ↔ ∀ (a b : R) (p : Polynomial R), b ≠ 0 → p.Monic →
      (p.scaleRoots b).IsRoot a → b ∣ a := by
  let φ := algebraMap R (FractionRing R)
  rw [isIntegrallyClosed_iff (FractionRing R)]
  constructor
  · intro closed a b p hb monic root
    have ne : φ b ≠ 0 := by simpa [φ] using hb
    have eq : φ a = φ b * (φ a / φ b) := (mul_div_cancel₀ _ ne).symm
    obtain ⟨c, hc : φ c = _⟩ := closed ⟨p, monic, eval₂_eq_zero_of_isRoot_scaleRoots root φ ne eq⟩
    exact ⟨c, IsFractionRing.injective R (FractionRing R) (by rw [map_mul, hc, ← eq])⟩
  · rintro dvd x ⟨p, monic, root⟩
    obtain ⟨a, b, mem, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hb := nonZeroDivisors.ne_zero mem
    have ne : φ b ≠ 0 := by simpa [φ] using hb
    have scaled : (p.scaleRoots b).IsRoot a := by
      simpa [φ, mul_div_cancel₀ _ ne] using scaleRoots_eval₂_eq_zero (s := b) φ root
    obtain ⟨c, rfl⟩ := dvd a b p hb monic scaled
    exact ⟨c, by simp [hb]⟩

theorem IsIntegral.isAlmostIntegral_of_mem_closure {Ω : Type*} [Field Ω] {R : Subring Ω} {s : Ω}
    (hs : IsIntegral R s) (mem : s ∈ Subfield.closure R) : IsAlmostIntegral R s := by
  obtain ⟨n, hn, d, hd, rfl⟩ := Subfield.mem_closure_iff.1 mem
  rw [R.closure_eq] at hn hd
  refine hs.isAlmostIntegral_of_exists_smul_mem_range ?_
  obtain rfl | ne := eq_or_ne d 0
  · exact ⟨1, by simp⟩
  · exact ⟨⟨d, hd⟩, by simpa [Subtype.ext_iff], ⟨n, hn⟩, (mul_div_cancel₀ n ne).symm⟩
