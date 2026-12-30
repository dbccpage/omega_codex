import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.TwistPrimitiveElementStatement

noncomputable section

namespace PadicSections
namespace G
namespace SeparablePrimitiveElementExistence

open Polynomial IntermediateField

theorem sep_pow {p : ℕ} (hp : p.Prime) {L Om : Type} [Field L] [Field Om] [Algebra L Om]
    [CharP Om p] {z : Om} (hz : IsAlgebraic L z) : ∃ n, IsSeparable L (z ^ p ^ n) := by
  haveI : CharP L p := (CharP.charP_iff_prime_eq_zero hp).mpr ((algebraMap L Om).injective (by
    rw [map_natCast, CharP.cast_eq_zero, map_zero]))
  have hint : IsIntegral L z := hz.isIntegral
  obtain ⟨n, g, hgs, hge⟩ := Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hint)
    hp.ne_zero
  refine ⟨n, ?_⟩
  have hroot : aeval (z ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hge, minpoly.aeval]
  have hint' : IsIntegral L (z ^ p ^ n) := hint.pow _
  exact hgs.of_dvd (minpoly.dvd L _ hroot)

theorem sepPrim : SeparablePrimitiveElement.SepPrim := by
  intro p hp L Om _ _ _ _ s hs
  classical
  have hn : ∀ z ∈ s, ∃ n, IsSeparable L (z ^ p ^ n) := fun z hz => sep_pow hp (hs z hz)
  choose! n hn using hn
  set e := s.sup n with he
  have hsep : ∀ z ∈ s, IsSeparable L (z ^ p ^ e) := by
    intro z hz
    have hle : n z ≤ e := Finset.le_sup hz
    have h1 : z ^ p ^ n z ∈ separableClosure L Om := mem_separableClosure_iff.mpr (hn z hz)
    have h2 : (z ^ p ^ n z) ^ p ^ (e - n z) ∈ separableClosure L Om := pow_mem h1 _
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle] at h2
    exact mem_separableClosure_iff.mp h2
  set T : Set Om := (fun z => z ^ p ^ e) '' (s : Set Om) with hT
  haveI : Finite T := (s.finite_toSet.image _).to_subtype
  have hTint : ∀ w ∈ T, IsIntegral L w := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((hs z hz).isIntegral).pow _
  haveI : FiniteDimensional L (adjoin L T) := finiteDimensional_adjoin hTint
  haveI : Algebra.IsSeparable L (adjoin L T) := by
    rw [isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨z, hz, rfl⟩
    exact hsep z hz
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L (adjoin L T)
  have hαint : IsIntegral L α := Algebra.IsIntegral.isIntegral α
  refine ⟨e, (α : Om), (hαint.map (adjoin L T).val).isAlgebraic, α.2, ?_⟩
  intro w hw
  have hmem : (⟨w, hw⟩ : adjoin L T) ∈ (L⟮α⟯ : IntermediateField L (adjoin L T)) := by
    rw [hα]; trivial
  have hmem' : (⟨w, hw⟩ : adjoin L T) ∈ (L⟮α⟯).toSubalgebra := hmem
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hαint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem'
  obtain ⟨P, hP⟩ := hmem'
  refine ⟨P, ?_⟩
  have hP' : aeval α P = ⟨w, hw⟩ := hP
  have := congrArg (adjoin L T).val hP'
  rw [← Polynomial.aeval_algHom_apply] at this
  exact this.symm

end SeparablePrimitiveElementExistence
end G
end PadicSections
