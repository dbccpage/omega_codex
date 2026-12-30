import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Germs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.PrimitiveNullHomotopy
open IsLocalRing

theorem regular_of_sup {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {I : Ideal B} {w : B}
    (r : IsRegularLocalRing (B ⧸ I ⊔ .span {w})) (reg : ∀ x, w * x ∈ I → x ∈ I) :
    IsRegularLocalRing (B ⧸ I) ∧ w ∉ I ⊔ maximalIdeal B ^ 2 := by
  have hne : I ⊔ Ideal.span {w} ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top hne le_sup_left
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (B ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  set w' : B ⧸ I := Ideal.Quotient.mk I w with hw'
  have hmap : (Ideal.span {w}).map (Ideal.Quotient.mk I) = Ideal.span {w'} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e : ((B ⧸ I) ⧸ Ideal.span {w'}) ≃+* (B ⧸ I ⊔ Ideal.span {w}) :=
    (Ideal.quotEquivOfEq hmap.symm).trans (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {w}))
  have rq : IsRegularLocalRing ((B ⧸ I) ⧸ Ideal.span {w'}) := .of_ringEquiv e.symm
  have sreg : IsSMulRegular (B ⧸ I) w' := by
    intro a b h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    apply reg
    rw [mul_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, sub_eq_zero]
    simpa [hw', smul_eq_mul] using h
  have wr : RingTheory.Sequence.IsWeaklyRegular (B ⧸ I) [w'] :=
    (RingTheory.Sequence.isWeaklyRegular_cons_iff (B ⧸ I) w' []).2 ⟨sreg, .nil _ _⟩
  have : IsRegularLocalRing ((B ⧸ I) ⧸ Ideal.ofList [w']) := by
    rw [Ideal.ofList_singleton]; exact rq
  have ra : IsRegularLocalRing (B ⧸ I) := ArtinAllFields.RegularLocalRings.of_quotient wr
  refine ⟨ra, fun hw => ?_⟩
  have m2 : w' ∈ maximalIdeal (B ⧸ I) ^ 2 := by
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hw
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at this
  obtain ⟨a, ha, hax⟩ := Ideal.mem_mul_span_singleton.1
    (ArtinAllFields.EF.LocalRingUniversalProperty.inf_sq (Ideal.span {w'}) (Ideal.mem_span_singleton_self w') m2)
  have u : IsUnit (1 - a) :=
    (isUnit_or_isUnit_one_sub_self a).resolve_left ((mem_maximalIdeal a).1 ha)
  have h0 : w' = 0 := by
    refine u.mul_right_eq_zero.1 ?_
    rw [sub_mul, one_mul, hax, sub_self]
  exact one_ne_zero (sreg (by simp [h0] : w' • (1 : B ⧸ I) = w' • 0))

end ArtinAllFieldsProofs.PrimitiveNullHomotopy
