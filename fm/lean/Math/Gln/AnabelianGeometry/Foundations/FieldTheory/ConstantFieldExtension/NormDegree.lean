import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.MultiplicativeDegreeFunction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

open HE

section

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]

omit [CharP (Cl K) p] in
theorem zero_mem_kSet₂ : (0 : Cl K) ∈ kSet (K := K) p :=
  ⟨1, le_rfl, by rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩

def ClosureConstantsSubfield : Subfield (Cl K) where
  carrier := kSet (K := K) p
  mul_mem' ha hb := (constants_closed_add_mul p ha hb).2.1
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' ha hb := (constants_closed_add_mul p ha hb).1
  zero_mem' := zero_mem_kSet₂ p
  neg_mem' {x} hx := by
    have := (constants_closed_add_mul p (zero_mem_kSet₂ p) hx).2.2
    rwa [zero_sub] at this
  inv_mem' x hx := by
    obtain ⟨n, hn, h⟩ := hx
    exact ⟨n, hn, by rw [inv_pow, h]⟩

end

def FiniteOverTranscendental : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] [CharP (Cl K) p],
    B.IsFunField ka K → ∀ (E : IntermediateField K (Cl K)), FiniteDimensional K E →
    ∀ s0 ∈ CompositumWithConstants p E, s0 ∉ kSet (K := K) p →
    Transcendental (ClosureConstantsSubfield (K := K) p) s0 ∧
    FiniteDimensional (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {s0})
      (IntermediateField.adjoin (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {s0})
        (CompositumWithConstants p E : Set (Cl K)))

theorem intDegree_X_pow {k : Type} [Field k] (n : ℕ) :
    RatFunc.intDegree ((RatFunc.X : RatFunc k) ^ n) = n := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]

theorem nonconstantHasNonzeroDegree_of_finite (h : FiniteOverTranscendental) : NonconstantHasNonzeroDegree := by
  classical
  intro p hp ka K _ _ _ _ _ hF E hfin s0 hs0 hk
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  obtain ⟨htr, hfd⟩ := h p ka K hF E hfin s0 hs0 hk
  let kb := ClosureConstantsSubfield (K := K) p
  let F := IntermediateField.adjoin kb {s0}
  let T := IntermediateField.adjoin F (CompositumWithConstants p E : Set (Cl K))
  have : FiniteDimensional F T := hfd
  have : Module.Free F T := Module.Free.of_divisionRing _ _
  let ψ := (RatFunc.algEquivOfTranscendental s0 htr).symm
  have hsub : ∀ a ∈ CompositumWithConstants p E, a ∈ T := fun a ha => IntermediateField.subset_adjoin F _ ha
  let φ : Cl K → ℤ := fun a => if ha : a ∈ CompositumWithConstants p E then
    RatFunc.intDegree (ψ (Algebra.norm F (⟨a, hsub a ha⟩ : T))) else 0
  have hne : ∀ a (ha : a ∈ CompositumWithConstants p E), a ≠ 0 → ψ (Algebra.norm F (⟨a, hsub a ha⟩ : T)) ≠ 0 := by
    intro a ha ha0
    rw [ne_eq, map_eq_zero_iff _ ψ.injective]
    exact Algebra.norm_ne_zero_iff.2 (fun h0 => ha0 (congrArg Subtype.val h0))
  refine ⟨φ, ?_, ?_⟩
  · intro a ha b hb ha0 hb0
    have hab : a * b ∈ CompositumWithConstants p E := mul_mem ha hb
    simp only [φ, dif_pos ha, dif_pos hb, dif_pos hab]
    have e : (⟨a * b, hsub _ hab⟩ : T) = ⟨a, hsub a ha⟩ * ⟨b, hsub b hb⟩ := rfl
    rw [e, map_mul, map_mul, RatFunc.intDegree_mul (hne a ha ha0) (hne b hb hb0)]
  · simp only [φ, dif_pos hs0]
    have e : (⟨s0, hsub s0 hs0⟩ : T) = algebraMap F T (IntermediateField.AdjoinSimple.gen kb s0) :=
      rfl
    rw [e, Algebra.norm_algebraMap, map_pow, RatFunc.algEquivOfTranscendental_symm_gen,
      intDegree_X_pow]
    exact_mod_cast (Module.finrank_pos (R := F) (M := T)).ne'

end G
end PadicSections

end
