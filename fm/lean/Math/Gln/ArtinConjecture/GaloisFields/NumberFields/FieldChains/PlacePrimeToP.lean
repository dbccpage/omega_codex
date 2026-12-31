import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinSoluble
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeOperator

theorem not_p_mem {p : ℕ} [Fact p.Prime] (B : ArtinSoluble.Z.Base p) {star : Bool} (K : IntermediateField ℚ Qb) [NumberField K]
    {G : Subgroup GQ} {S T : Set QPlace} (h : B.IsModulus star G S T) {w : RamanujanSelberg.Pl K} (hw : w ∉ ArtinGalois.Z.auxiliaryObject₂ K S) :
    (p : 𝓞 K) ∉ w.asIdeal := by
  intro hp
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  haveI : Algebra.IsIntegral (𝓞 K) AlgebraicIntegers₃ := Algebra.IsIntegral.tower_top (R := ℤ)
  haveI : FaithfulSMul (𝓞 K) AlgebraicIntegers₃ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y h =>
    RingOfIntegers.ext (Subtype.ext (congrArg (fun z : AlgebraicIntegers₃ => (z : Qb)) h))
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AlgebraicIntegers₃) w.asIdeal
  have hPw : P.comap (algebraMap (𝓞 K) AlgebraicIntegers₃) = w.asIdeal := hl.over.symm
  let v : QPlace := ⟨P, hP⟩
  have hv : v.char = p := QPlace.char_eq_of_mem Fact.out (by
    have : (p : 𝓞 K) ∈ P.comap (algebraMap (𝓞 K) AlgebraicIntegers₃) := hPw.symm ▸ hp
    simpa using Ideal.mem_comap.1 this)
  obtain ⟨g, hg⟩ := QPlace.exists_smul_eq (v := B.inducedPlace 1) (w := v) (by rw [ArtinSoluble.Z.Base.char_inducedPlace, hv])
  have h1 : B.inducedPlace 1 ∈ ArtinSoluble.Z.placesOf B.ι {1} := by rw [B.placesOf_eq]; exact ⟨1, rfl, rfl⟩
  have h2 : v ∈ ArtinSoluble.Z.placesOf B.ι Set.univ := hg ▸ ArtinSoluble.Z.smul_mem_placesOf h1 fun _ _ => trivial
  obtain ⟨a, -, ha⟩ := h2
  refine hw ⟨v, ?_, hPw.symm⟩
  by_cases he : a ∈ B.type star
  · exact h.sub (h.P_sub ⟨a, he, ha⟩)
  · refine (h.ConjugatePlaces_subset ⟨a, ?_, ha⟩).1
    have : ¬ (a ∈ B.E ↔ star = false) := he
    show a ∈ B.E ↔ (!star) = false
    cases star <;> simp_all

end ArtinGaloisProofs.CochainHeckeOperator
