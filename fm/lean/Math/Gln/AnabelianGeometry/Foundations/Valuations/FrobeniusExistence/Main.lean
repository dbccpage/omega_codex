import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main

namespace PadicSections
namespace G
open Polynomial

theorem below_ne_top₂ {K : Type} [Field K] (s : ValuationSubring (HE.Cl K)) (hs : s ≠ ⊤) :
    HE.below s ≠ ⊤ := by
  intro htop
  apply hs
  rw [eq_top_iff]
  intro a _
  have hK : ∀ k : K, algebraMap K (HE.Cl K) k ∈ s := by
    intro k
    have : k ∈ HE.below s := by rw [htop]; trivial
    exact this
  let ψ : K →+* s := (algebraMap K (HE.Cl K)).codRestrict s hK
  have hcomp : (algebraMap s (HE.Cl K)).comp ψ = algebraMap K (HE.Cl K) := by ext; rfl
  obtain ⟨f, hfm, hf⟩ := Algebra.IsIntegral.isIntegral (R := K) a
  have hI : IsIntegral s a := ⟨f.map ψ, hfm.map ψ, by rw [eval₂_map, hcomp]; exact hf⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := s) (K := HE.Cl K)).1 hI
  rw [← hy]; exact y.2

theorem algebraMap_finite_mem_below {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (s : ValuationSubring (HE.Cl K)) (c : ka) : algebraMap ka K c ∈ HE.below s := by
  letI : Fintype ka := Fintype.ofFinite ka
  change algebraMap K (HE.Cl K) (algebraMap ka K c) ∈ s
  set x := algebraMap K (HE.Cl K) (algebraMap ka K c)
  have hx : x ^ Fintype.card ka = x := by
    simp only [x, ← map_pow, FiniteField.pow_card]
  by_contra hxs
  rw [← s.valuation_le_one_iff, not_le] at hxs
  have h2 : 1 < Fintype.card ka := Fintype.one_lt_card
  have := lt_self_pow₀ hxs h2
  rw [← map_pow, hx] at this
  exact lt_irrefl _ this

theorem finite_residueField_below {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (s : ValuationSubring (HE.Cl K)) (hs : s ≠ ⊤) :
    Finite (IsLocalRing.ResidueField (HE.below s)) := by
  classical
  let V : B.HPlace ka K := ⟨HE.below s, algebraMap_finite_mem_below s, below_ne_top₂ s hs⟩
  haveI := placeResidueFieldFinite_holds ka K hK V
  haveI : Finite (V.ring ⧸ (V.max).comap V.ring.subtype) := Module.finite_of_finite ka
  let f : HE.below s → (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    fun a => Submodule.Quotient.mk ⟨(a : K), a.2⟩
  let F : IsLocalRing.ResidueField (HE.below s) → (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    fun r => f (Classical.choose (Ideal.Quotient.mk_surjective r))
  have hf : ∀ a b : HE.below s, f a = f b →
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (HE.below s)) a =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (HE.below s)) b := by
    intro a b h
    have h' := (Submodule.Quotient.eq _).1 h
    have h'' : (HE.below s).valuation ((a : K) - (b : K)) < 1 := h'
    rw [Ideal.Quotient.eq, (HE.below s).valuation_lt_one_iff]
    exact_mod_cast h''
  refine Finite.of_injective F (fun r1 r2 h => ?_)
  have e1 := Classical.choose_spec (Ideal.Quotient.mk_surjective r1)
  have e2 := Classical.choose_spec (Ideal.Quotient.mk_surjective r2)
  exact e1.symm.trans ((hf _ _ h).trans e2)

theorem frobeniusExistsAtValuationRing_holds : FrobeniusExistsAtValuationRing := by
  intro p ka K _ _ _ _ _ hK hp s hs
  haveI := finite_residueField_below hK s hs
  set R := IsLocalRing.ResidueField (HE.below s)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpK : (p : K) = 0 := by
    rw [← map_natCast (algebraMap ka K), CharP.cast_eq_zero, map_zero]
  have hpA : (p : HE.below s) = 0 := Subtype.ext (by simpa using hpK)
  haveI : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (IsLocalRing.residue (HE.below s)), hpA, map_zero])
  letI : Fintype R := Fintype.ofFinite R
  obtain ⟨d, -, hd⟩ := FiniteField.card R p
  obtain ⟨g, hstab, hfr⟩ := exists_frobenius_algClosure_pow_card s 1
  refine ⟨g, d, d.pos, hstab, fun a ha => ?_⟩
  have h := hfr a ha
  rwa [pow_one, Nat.card_eq_fintype_card, hd] at h

end G
end PadicSections
