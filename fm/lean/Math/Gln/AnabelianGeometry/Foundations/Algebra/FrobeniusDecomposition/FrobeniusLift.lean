import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EtaleExtension
import Gln.AnabelianGeometry.Foundations.Algebra.Hensel.NilpotentIdeal

noncomputable section

namespace PadicSections
namespace G
namespace UnitLiftingQuotient

open Polynomial

theorem isUnit_of_quot {B : Type} [CommRing B] {I : Ideal B} {n : ℕ} (hn : I ^ n = ⊥) (x : B)
    (hx : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by
  obtain ⟨w, hw⟩ := hx.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hm : x * y - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, map_one, sub_self]
  have hnil : IsNilpotent (x * y - 1) := by
    refine ⟨n, ?_⟩
    have := Ideal.pow_mem_pow hm n
    rw [hn] at this
    simpa using this
  have hu : IsUnit (1 + (x * y - 1)) := hnil.isUnit_one_add
  rw [add_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem lift_exists (A0 : Type) [CommRing A0] (p f : ℕ) (hp : p.Prime) (hnil : IsNilpotent (p : A0))
    (si : A0 →+* A0) (hsi : ∀ a, ∃ b, si a - a ^ (p ^ f) = p * b) (F : A0[X])
    (hu : IsUnit (aeval (AdjoinRoot.root F) (derivative F))) :
    ∃ si' : AdjoinRoot F →+* AdjoinRoot F,
      (∀ a, si' (AdjoinRoot.of F a) = AdjoinRoot.of F (si a)) ∧
      (∃ b, si' (AdjoinRoot.root F) - AdjoinRoot.root F ^ (p ^ f) = p * b) := by
  set I : Ideal (AdjoinRoot F) := Ideal.span {((p : ℕ) : AdjoinRoot F)} with hI
  obtain ⟨n, hn⟩ := hnil
  have hIn : I ^ n = ⊥ := by
    rw [hI, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_natCast (AdjoinRoot.of F),
      ← map_pow, hn, map_zero]
  let π := Ideal.Quotient.mk I
  have hp0 : ((p : ℕ) : AdjoinRoot F ⧸ I) = 0 := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  set G := F.map ((AdjoinRoot.of F).comp si) with hG
  set a := AdjoinRoot.root F ^ (p ^ f)
  have E : π (eval₂ ((AdjoinRoot.of F).comp si) a F) = 0 ∧
      π (eval₂ ((AdjoinRoot.of F).comp si) a (derivative F)) =
        π (aeval (AdjoinRoot.root F) (derivative F)) ^ (p ^ f) := by
    rcases subsingleton_or_nontrivial (AdjoinRoot F ⧸ I) with h | h
    · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (AdjoinRoot F ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    let fr := iterateFrobenius (AdjoinRoot F ⧸ I) p f
    have hfr : ∀ x, fr x = x ^ (p ^ f) := fun x => iterateFrobenius_def p f x
    have hh : π.comp ((AdjoinRoot.of F).comp si) = fr.comp (π.comp (AdjoinRoot.of F)) := by
      ext c
      obtain ⟨b, hb⟩ := hsi c
      rw [sub_eq_iff_eq_add] at hb
      simp only [RingHom.comp_apply, hfr, hb, map_add, map_mul, map_natCast, hp0, zero_mul,
        zero_add, map_pow]
    have hpa : π a = fr (π (AdjoinRoot.root F)) := by rw [hfr, map_pow]
    constructor
    · rw [hom_eval₂, hh, hpa, ← hom_eval₂, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero, map_zero]
    · rw [hom_eval₂, hh, hpa, ← hom_eval₂, ← hom_eval₂, aeval_def, AdjoinRoot.algebraMap_eq, hfr]
  have ha : G.eval a ∈ I := by
    rw [hG, eval_map, ← Ideal.Quotient.eq_zero_iff_mem]; exact E.1
  have hua : IsUnit (G.derivative.eval a) := by
    rw [hG, derivative_map, eval_map]
    refine isUnit_of_quot hIn _ ?_
    rw [E.2]
    exact (hu.map π).pow _
  obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := PadicSections.G.HenselNilpotentIteration.hensn_holds (AdjoinRoot F) I ⟨n, hIn⟩ G a ha hua
  rw [hG, eval_map] at hb2
  refine ⟨AdjoinRoot.lift ((AdjoinRoot.of F).comp si) b hb2, fun c => ?_, ?_⟩
  · simp
  · rw [AdjoinRoot.lift_root]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb1
    exact ⟨c, by rw [← hc, mul_comm]⟩

end UnitLiftingQuotient
end G
end PadicSections
