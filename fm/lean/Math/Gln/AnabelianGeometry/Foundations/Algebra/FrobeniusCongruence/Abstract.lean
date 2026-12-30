import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusCongruence.WittVectors
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusCongruence.Extensionality

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusCongruenceAbstract

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem rk_cong {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (n κ : ℕ)
    (c : WittLevelRing om (p ^ n) κ) : ∃ b, c ^ (p ^ n) - c = (p : WittLevelRing om (p ^ n) κ) * b := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨b, hb⟩ := PadicSections.G.WittVectorFrobeniusCongruence.w_cong om n w
  exact ⟨Ideal.Quotient.mk _ b, by rw [← map_pow, ← map_sub, hb, map_mul, map_natCast]⟩

theorem abs_cong {A : Type} [CommRing A] (p n : ℕ) [Fact p.Prime] (si : A →+* A) (S : Set A)
    (hext : ∀ f g : A →+* A ⧸ Ideal.span {(p : A)}, (∀ s ∈ S, f s = g s) → f = g)
    (hS : ∀ s ∈ S, ∃ b, si s - s ^ (p ^ n) = (p : A) * b) (a : A) :
    ∃ c, si a - a ^ (p ^ n) = (p : A) * c := by
  set I : Ideal A := Ideal.span {(p : A)}
  have hI : ∀ u v : A, (∃ b, u - v = (p : A) * b) →
      Ideal.Quotient.mk I u = Ideal.Quotient.mk I v := by
    rintro u v ⟨b, hb⟩
    rw [Ideal.Quotient.eq, hb]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  suffices h : Ideal.Quotient.mk I (si a) = Ideal.Quotient.mk I (a ^ (p ^ n)) by
    rw [Ideal.Quotient.eq] at h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨b, by rw [← hb, mul_comm]⟩
  by_cases hnt : Nontrivial (A ⧸ I)
  · have hp0 : ((p : ℕ) : A ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
    have key : (Ideal.Quotient.mk I).comp si =
        (iterateFrobenius (A ⧸ I) p n).comp (Ideal.Quotient.mk I) := by
      apply hext
      intro s hs
      simp only [RingHom.comp_apply, iterateFrobenius_def]
      rw [← map_pow]
      exact hI _ _ (hS s hs)
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, iterateFrobenius_def] at this
    rw [this, map_pow]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

end FrobeniusCongruenceAbstract
end G
end PadicSections
