import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L

theorem FixedCoverP.char_ofQ (p : ℕ) (P : QPlace) : (Place.ofQ p P).char = Filter.Germ.const P.char :=
  Place.char_ofSeq (p := p) (fun _ => P)

theorem FixedCoverP.mem_iff (p : ℕ) [hp : Fact p.Prime] (P : QPlace) : (p : AlgebraicIntegers₃) ∈ P.ideal ↔ P.char = p :=
  ⟨fun h => QPlace.char_eq_of_mem hp.out h, fun h => h ▸ QPlace.char_mem P⟩

theorem FixedCoverP.mem_under (K : IntermediateField ℚ Qb) [NumberField K] (P : QPlace) (n : ℕ) :
    (n : NumberField.RingOfIntegers (Sh.FieldType₂ K)) ∈ (Sh.FieldType₂.under K P).asIdeal ↔ (n : AlgebraicIntegers₃) ∈ P.ideal := by
  show (n : NumberField.RingOfIntegers K) ∈ Ideal.under (NumberField.RingOfIntegers K) P.ideal ↔ _
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem fixedCover_holds : CohomologyComparison.FixedCover := by
  intro p _ D 𝔫 S hS
  have := 𝔫.nf
  refine ⟨fun i h => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨P, hP⟩, k⟩ := i
    apply hP
    rw [ArtinAllFields.Fld.Lev.prime_mem_primes]
    apply S.isLevel.pPlaces_subset
    show (Place.ofQ p P).char = (p : ℕ)
    rw [FixedCoverP.char_ofQ, ((FixedCoverP.mem_iff p P).1 ((FixedCoverP.mem_under 𝔫.fld P p).1 h))]
    rfl
  · obtain ⟨P, rfl⟩ := C.Zeta.place_surjective_of_field 𝔫.fld w
    refine ⟨P, rfl, fun h => ?_⟩
    rw [ArtinAllFields.Fld.Lev.prime_mem_primes] at h
    rcases hS _ h with h | h
    · have hc : (Place.ofQ p P).char = (p : ℕ) := h
      rw [FixedCoverP.char_ofQ] at hc
      exact hw ((FixedCoverP.mem_under 𝔫.fld P p).2 ((FixedCoverP.mem_iff p P).2 (Filter.Germ.const_inj.1 hc)))
    · exact h.1 ⟨P.char, FixedCoverP.char_ofQ p P⟩

end ArtinAllFieldsProofs.EfAuto
