import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace PlaceWithGivenResidue

open HE Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem place_exists (c : RatFuncZModClosure p) (hc : c ∈ kSet (K := RatFunc (ZMod p)) p) :
    ∃ W : ValuationSubring (RatFuncZModClosure p), W.valuation (cX p - c) < 1 ∧ cX p - c ≠ 0 := by
  classical
  have hX : Transcendental (ZMod p) (cX p) := by
    unfold cX
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective]
    exact RatFunc.transcendental_X
  obtain ⟨N, hN, hcN⟩ := hc
  have hcalg : IsAlgebraic (ZMod p) c :=
    ⟨X ^ (p ^ N) - X, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (by omega)
      hp.out.one_lt, by simp [hcN]⟩
  have hy : Transcendental (ZMod p) (cX p - c) := by
    intro hya
    apply hX
    have := hya.add hcalg
    simpa using this
  have hy0 : cX p - c ≠ 0 := fun h => hy (by rw [h]; exact isAlgebraic_zero)
  let A : Subring (RatFuncZModClosure p) := (Algebra.adjoin (ZMod p) {cX p - c}).toSubring
  have hyA : cX p - c ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  let I : Ideal A := Ideal.span {⟨cX p - c, hyA⟩}
  have hI : I ≠ ⊤ := by
    intro hT
    have h1 : (1 : A) ∈ I := hT ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
    have hr' : (r : RatFuncZModClosure p) * (cX p - c) = 1 := congrArg Subtype.val hr
    have hrA : (r : RatFuncZModClosure p) ∈ Algebra.adjoin (ZMod p) {cX p - c} := r.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hrA
    obtain ⟨f, hf⟩ := hrA
    apply hy
    refine ⟨f * X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun q => Polynomial.coeff q 0) h0
      simp at this
    · simp only [map_sub, map_mul, aeval_X, map_one]
      have hf' : (aeval (cX p - c)) f = (r : RatFuncZModClosure p) := hf
      rw [hf', hr', sub_self]
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hyB : cX p - c ∈ B.nonunits :=
    hB ⟨⟨cX p - c, hyA⟩, Ideal.subset_span (Set.mem_singleton _), rfl⟩
  exact ⟨B, B.mem_nonunits_iff.mp hyB, hy0⟩

end PlaceWithGivenResidue
end G
end PadicSections

end
