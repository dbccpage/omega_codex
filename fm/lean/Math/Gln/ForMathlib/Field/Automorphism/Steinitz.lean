import Gln.ForMathlib.Field.Adjoin
import Gln.ForMathlib.Field.Automorphism.Galois
import Gln.ForMathlib.Field.Transcendence.AlgebraicIndependent

open Cardinal Set

universe u v

variable {L L' : Type u} [Field L] [Field L'] [IsAlgClosed L] [IsAlgClosed L']

namespace IsAlgClosed

variable {R : Type v} [CommRing R]

theorem exists_algEquiv_apply_eq_of_trdeg_eq {k : Type*} [CommRing k] [Algebra k R] [Algebra k L]
    [Algebra k L'] {ι : R →ₐ[k] L} {ι' : R →ₐ[k] L'} (ker_eq : RingHom.ker ι = RingHom.ker ι')
    (trdeg_eq : Algebra.trdeg ι.range L = Algebra.trdeg ι'.range L') :
    ∃ σ : L ≃ₐ[k] L', ∀ x, σ (ι x) = ι' x := by
  let e : ι.range ≃ₐ[k] ι'.range := (Ideal.quotientKerEquivRange ι).symm.trans <|
    (Ideal.quotientEquivAlgOfEq k ker_eq).trans (Ideal.quotientKerEquivRange ι')
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ι.range L
  obtain ⟨B', hB'⟩ := exists_isTranscendenceBasis ι'.range L'
  obtain ⟨b⟩ : Nonempty (B ≃ B') := by
    rw [← Cardinal.eq, hB.cardinalMk_eq_trdeg, hB'.cardinalMk_eq_trdeg, trdeg_eq]
  have := isAlgClosure_of_transcendence_basis _ hB
  have := isAlgClosure_of_transcendence_basis _ hB'
  let ρ := hB.1.aevalEquiv.symm.toRingEquiv.trans <| (MvPolynomial.mapEquiv B e.toRingEquiv).trans
    ((MvPolynomial.renameEquiv _ b).trans hB'.1.aevalEquiv).toRingEquiv
  let σ := IsAlgClosure.equivOfEquiv L L' ρ
  have value (x) : σ (ι x) = ι' x := by
    simpa [ρ, e] using! IsAlgClosure.equivOfEquiv_algebraMap L L' ρ
      (algebraMap ι.range _ (Ideal.quotientKerEquivRange ι x))
  exact ⟨.ofRingEquiv (f := σ) fun c ↦ by simpa using value (algebraMap k R c), value⟩

theorem exists_algEquiv_apply_eq_of_ker_eq {k : Type*} [Field k] [Algebra k R] [Algebra k L]
    (finite : Algebra.trdeg k R < ℵ₀) {ι ι' : R →ₐ[k] L} (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ σ : Gal(L/k), ∀ x, σ (ι x) = ι' x := by
  have sum (f : R →ₐ[k] L) : (Algebra.trdeg k (R ⧸ RingHom.ker f)).lift +
      (Algebra.trdeg f.range L).lift = Cardinal.lift.{v} (Algebra.trdeg k L) := by
    rw [(Ideal.quotientKerEquivRange f).lift_trdeg_eq, ← lift_add, trdeg_add_eq]
  have small : Algebra.trdeg k (R ⧸ RingHom.ker ι) < ℵ₀ :=
    (trdeg_le_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)).trans_lt finite
  refine exists_algEquiv_apply_eq_of_trdeg_eq ker_eq (lift_injective ?_)
  exact Cardinal.eq_of_add_eq_add_left (by rw [sum, ker_eq, sum]) (lift_lt_aleph0.2 small)

theorem exists_ringEquiv_apply_eq_of_ker_eq [Countable R] [Uncountable L] (card_eq : #L = #L')
    {ι : R →+* L} {ι' : R →+* L'} (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ σ : L ≃+* L', ∀ x, σ (ι x) = ι' x := by
  have : Countable ι.toIntAlgHom.range := (countable_range ι).to_subtype
  have : Countable ι'.toIntAlgHom.range := (countable_range ι').to_subtype
  have : Uncountable L' := aleph0_lt_mk_iff.1 (aleph0_lt_mk.trans_eq card_eq)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_trdeg_eq (ι := ι.toIntAlgHom) (ι' := ι'.toIntAlgHom)
    ker_eq (by simp only [Algebra.trdeg_eq_cardinalMk_of_uncountable, card_eq])
  exact ⟨σ, hσ⟩

end IsAlgClosed

variable {F : Type*} [Field F] [Algebra F L] {a b : L}

theorem IntermediateField.exists_algEquiv_extend_of_isAlgebraic {E : IntermediateField F L}
    [Algebra.IsAlgebraic F E] (ι : E →ₐ[F] L) : ∃ τ : Gal(L/F), ∀ a : E, τ a = ι a :=
  IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq (ι := E.val) (trdeg_eq_zero.trans_lt aleph0_pos)
    (Ideal.ext (by simp))

theorem Transcendental.exists_algEquiv_apply_eq (ha : Transcendental F a)
    (hb : Transcendental F b) : ∃ σ : L ≃ₐ[F] L, σ a = b := by
  rw [transcendental_iff_ker_eq_bot] at ha hb
  obtain ⟨σ, hσ⟩ :=
    IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType (ha.trans hb.symm)
  exact ⟨σ, by simpa using hσ .X⟩

theorem Transcendental.exists_algEquiv_apply_eq_add (ha : Transcendental F a)
    (hb : IsAlgebraic F b) : ∃ σ : L ≃ₐ[F] L, σ a = a + b :=
  ha.exists_algEquiv_apply_eq fun sum ↦ ha (by simpa using sum.sub hb)

theorem IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv {F L : Type*} [Field F] [CharZero F]
    [Field L] [Algebra F L] [IsAlgClosed L] {a : L} (fixed : ∀ φ : L ≃ₐ[F] L, φ a = a) :
    a ∈ range (algebraMap F L) := by
  have ha : IsAlgebraic F a := by
    by_contra transcendental
    obtain ⟨σ, moves⟩ : ∃ σ : Gal(L/F), σ a = a + 1 :=
      Transcendental.exists_algEquiv_apply_eq_add transcendental isAlgebraic_one
    simp [fixed] at moves
  let E := algebraicClosure F L
  let a' : E := ⟨a, ha.isIntegral⟩
  have invariant (τ : Gal(E/F)) : τ a' = a' := by
    obtain ⟨σ, hσ⟩ := E.exists_algEquiv_extend_of_isAlgebraic (E.val.comp τ.toAlgHom)
    exact Subtype.ext ((hσ a').symm.trans (fixed σ))
  obtain ⟨c, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a').2 invariant
  exact ⟨c, congrArg Subtype.val eq⟩

instance instIsInvariantAlgEquivOfCharZeroOfIsAlgClosed {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L] [IsAlgClosed L] :
    Algebra.IsInvariant F L Gal(L/F) :=
  ⟨fun _ ↦ IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv⟩
