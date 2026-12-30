import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

theorem exists_algEquiv_frobenius_pow_on_constants (p : ℕ) [Fact p.Prime] (kk K Om : Type) [Field kk] [Finite kk] [CharP kk p]
    [Field K] [Algebra kk K] [Field Om] [Algebra K Om] [IsAlgClosed Om] [Algebra.IsAlgebraic K Om]
    (hK : ∀ a : K, IsAlgebraic kk a → a ∈ Set.range (algebraMap kk K)) (n : ℕ) :
    ∃ ga : Om ≃ₐ[K] Om, ∀ x ∈ kO Om p, ga x = x ^ (Nat.card kk ^ n) := by
  classical
  have hp : p.Prime := Fact.out
  have hchK : CharP K p := (Algebra.charP_iff kk K p).1 inferInstance
  have hchO : CharP Om p := (Algebra.charP_iff K Om p).1 inferInstance
  haveI : IsAlgClosure K Om := ⟨inferInstance, inferInstance⟩
  haveI : Normal K Om := IsAlgClosure.normal K Om
  haveI := Fintype.ofFinite kk
  obtain ⟨f, -, hf⟩ := FiniteField.card kk p
  have hq : Nat.card kk = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card, hf]
  obtain ⟨g, hg⟩ := exists_algEquiv_frobenius_on_constants (ka := kk) (L := separableClosure K Om) hK
  let G := g.liftNormal Om
  have hsep : ∀ x ∈ kO Om p, x ∈ separableClosure K Om := by
    rintro x ⟨m, hm, hxm⟩
    rw [mem_separableClosure_iff]
    have hs := galois_poly_separable (K := K) p (p ^ m) (dvd_pow_self p (by omega))
    refine hs.of_dvd (minpoly.dvd K x ?_)
    simp [hxm]
  have hG : ∀ x ∈ kO Om p, G x = x ^ Nat.card kk := by
    intro x hx
    have h1 := AlgEquiv.liftNormal_commutes g Om ⟨x, hsep x hx⟩
    have h2 : g ⟨x, hsep x hx⟩ = ⟨x, hsep x hx⟩ ^ Nat.card kk := by
      apply hg
      obtain ⟨m, hm, hxm⟩ := hx
      refine ⟨m, hm, ?_⟩
      apply Subtype.ext
      have := pow_pow_mul_eq_self_of_pow_pow_eq_self₅ p m x hxm f
      simp only [SubmonoidClass.coe_pow]
      rw [hq, ← pow_mul, mul_comm, this]
    rw [h2] at h1
    simpa using h1
  have hmem : ∀ x ∈ kO Om p, x ^ Nat.card kk ∈ kO Om p := by
    rintro x ⟨m, hm, hxm⟩
    exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, hxm]⟩
  refine ⟨G ^ n, ?_⟩
  induction n with
  | zero => intro x _; simp
  | succ i ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply, hG x hx, ih _ (hmem x hx), ← pow_mul, ← pow_succ']

end LFunctionModPrime
end G
end PadicSections
