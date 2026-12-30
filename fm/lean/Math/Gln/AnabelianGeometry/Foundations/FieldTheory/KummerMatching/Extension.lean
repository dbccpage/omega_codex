import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.Statements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Constants

noncomputable section

namespace PadicSections
namespace G
namespace ConstantEmbeddingExtension

open Polynomial

open Classical in
def ext {L : Type} [Field L] (k : Subfield L) (f : k → k) (z : L) : L :=
  if h : z ∈ k then ((f ⟨z, h⟩ : k) : L) else z

theorem ext_mem {L : Type} [Field L] (k : Subfield L) (f : k → k) {z : L} (h : z ∈ k) :
    ext k f z = f ⟨z, h⟩ := by
  unfold ext
  rw [dif_pos h]

def mk {A L : Type} [Field A] [Field L] (k0 : Subfield A) (k : Subfield L) (f : A → L)
    (hm : ∀ x ∈ k0, f x ∈ k) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hf : ∀ x ∈ k0, ∀ y ∈ k0, f (x + y) = f x + f y ∧ f (x * y) = f x * f y) : k0 →+* k where
  toFun x := ⟨f x, hm x x.2⟩
  map_one' := Subtype.ext h1
  map_mul' x y := Subtype.ext (hf x x.2 y y.2).2
  map_zero' := Subtype.ext h0
  map_add' x y := Subtype.ext (hf x x.2 y y.2).1

theorem extend {A L : Type} [Field A] [Field L] [IsAlgClosed L] (p : ℕ) [hp : Fact p.Prime]
    (k0 : Subfield A) (k : Subfield L) (pow_k : ∀ z : k, ∃ n : ℕ, 1 ≤ n ∧ z ^ (p ^ n) = z)
    (hpk : ∀ z : L, (∃ n : ℕ, 1 ≤ n ∧ z ^ (p ^ n) = z) → z ∈ k)
    [CharP k p] (io' ps' : k0 →+* k) : ∃ σ : k ≃+* k, ∀ x, σ (io' x) = ps' x := by
  letI alg1 : Algebra k0 k := io'.toAlgebra
  letI alg2 : Algebra k0 L := (k.subtype.comp ps').toAlgebra
  haveI : Algebra.IsAlgebraic k0 k := ⟨fun z => by
    obtain ⟨n, hn, hzn⟩ := pow_k z
    refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero k0
      (Nat.one_lt_pow (by omega) hp.out.one_lt), ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X]
    exact sub_eq_zero.2 hzn⟩
  let φ : k →ₐ[k0] L := IsAlgClosed.lift
  have hφk : ∀ z : k, φ z ∈ k := by
    intro z
    obtain ⟨n, hn, hzn⟩ := pow_k z
    exact hpk _ ⟨n, hn, by rw [← map_pow, hzn]⟩
  let σ0 : k →+* k := (φ.toRingHom).codRestrict k hφk
  letI alg3 : Algebra (ZMod p) k := ZMod.algebra _ _
  let σA : k →ₐ[ZMod p] k :=
    { σ0 with
      commutes' := fun r => congrArg (fun f => f r)
        (RingHom.ext_zmod (σ0.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)) }
  haveI : Algebra.IsAlgebraic (ZMod p) k := ⟨fun z => by
    obtain ⟨n, hn, hzn⟩ := pow_k z
    refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero (ZMod p)
      (Nat.one_lt_pow (by omega) hp.out.one_lt), ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X]
    exact sub_eq_zero.2 hzn⟩
  have hbij : Function.Bijective σA := Algebra.IsAlgebraic.algHom_bijective σA
  refine ⟨RingEquiv.ofBijective σA hbij, fun x => ?_⟩
  apply Subtype.ext
  exact φ.commutes x

end ConstantEmbeddingExtension

end G
end PadicSections

namespace PadicSections
namespace G

open ConstantEmbeddingExtension in
theorem constantEmbeddingsConjugate_holds : ConstantEmbeddingsConjugate := by
  intro p _ K _ _ D _ io ps hio hps
  have hp : p.Prime := Fact.out
  letI : Algebra (ZMod p) D.Om := ZMod.algebra _ _
  letI : Algebra (ZMod p) (HE.Cl K) := ZMod.algebra _ _
  let k0 : Subfield D.Om := (algebraicClosure (ZMod p) D.Om).toSubfield
  let k : Subfield (HE.Cl K) := (algebraicClosure (ZMod p) (HE.Cl K)).toSubfield
  have m0 : ∀ x : D.Om, x ∈ k0 ↔ x ∈ HE.algebraicConstants p D := fun x => (ConstantSubfieldClosure.mem_iff p x).symm
  have m1 : ∀ y : HE.Cl K, y ∈ k ↔ y ∈ HE.kSet (K := K) p := fun y => (ConstantSubfieldClosure.mem_iff p y).symm
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 (Subtype.ext (by simp))
  have z0 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have pow_k : ∀ z : k, ∃ n : ℕ, 1 ≤ n ∧ z ^ (p ^ n) = z := by
    intro z
    obtain ⟨n, hn, hzn⟩ := (m1 _).1 z.2
    exact ⟨n, hn, Subtype.ext (by simpa using hzn)⟩
  let io' : k0 →+* k := mk k0 k io (fun x hx => (m1 _).2 (hio.2.1 ((m0 x).1 hx)))
    (PointwiseConstantAutomorphism.zero_of_add io (hio.2.2.2 0 z0 0 z0).1) hio.2.2.1
    (fun x hx y hy => hio.2.2.2 x ((m0 x).1 hx) y ((m0 y).1 hy))
  let ps' : k0 →+* k := mk k0 k ps (fun x hx => (m1 _).2 (hps.2.1 ((m0 x).1 hx)))
    (PointwiseConstantAutomorphism.zero_of_add ps (hps.2.2.2 0 z0 0 z0).1) hps.2.2.1
    (fun x hx y hy => hps.2.2.2 x ((m0 x).1 hx) y ((m0 y).1 hy))
  obtain ⟨σ, hσ⟩ := extend p k0 k pow_k (fun z hz => (m1 z).2 hz) io' ps'
  refine ⟨ext k σ.symm, ext k σ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    rw [ext_mem k _ ((m1 z).2 hz)]
    exact (m1 _).1 (σ.symm _).2
  · intro z hz
    rw [ext_mem k _ ((m1 z).2 hz)]
    exact (m1 _).1 (σ _).2
  · intro z hz
    have h := (m1 z).2 hz
    constructor
    · rw [ext_mem k _ h, ext_mem k _ (σ ⟨z, h⟩).2]
      simp
    · rw [ext_mem k _ h, ext_mem k _ (σ.symm ⟨z, h⟩).2]
      simp
  · rw [ext_mem k _ k.one_mem]
    show ((σ.symm 1 : k) : HE.Cl K) = 1
    rw [map_one]
    rfl
  · intro x hx y hy
    have hx' := (m1 x).2 hx
    have hy' := (m1 y).2 hy
    constructor
    · rw [ext_mem k _ (k.add_mem hx' hy'), ext_mem k _ hx', ext_mem k _ hy']
      show ((σ.symm (⟨x, hx'⟩ + ⟨y, hy'⟩) : k) : HE.Cl K) = _
      rw [map_add]
      rfl
    · rw [ext_mem k _ (k.mul_mem hx' hy'), ext_mem k _ hx', ext_mem k _ hy']
      show ((σ.symm (⟨x, hx'⟩ * ⟨y, hy'⟩) : k) : HE.Cl K) = _
      rw [map_mul]
      rfl
  · intro x hx
    have hxk : io x ∈ k := (m1 _).2 (hio.2.1 hx)
    rw [ext_mem k _ hxk]
    exact congrArg Subtype.val (hσ ⟨x, (m0 x).2 hx⟩)

end G
end PadicSections
