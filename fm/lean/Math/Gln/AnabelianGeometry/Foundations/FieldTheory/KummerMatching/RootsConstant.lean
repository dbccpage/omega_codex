import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.Statements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Constants

noncomputable section

namespace PadicSections
namespace G
namespace ConstantCoefficientRoots

open Polynomial IntermediateField

theorem root {L : Type} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (f : L[X]) (hf : f ≠ 0)
    (hc : ∀ n, ∃ k : ℕ, 1 ≤ k ∧ (f.coeff n) ^ (p ^ k) = f.coeff n) (x : L) (hx : f.eval x = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ x ^ (p ^ k) = x := by
  letI : Algebra (ZMod p) L := ZMod.algebra _ _
  set k0 := (algebraicClosure (ZMod p) L).toSubfield
  have hlift : f ∈ Polynomial.lifts (algebraMap k0 L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨f.coeff n, (ConstantSubfieldClosure.mem_iff p _).1 (hc n)⟩, rfl⟩
  obtain ⟨g, hg⟩ := Polynomial.mem_lifts _ |>.1 hlift
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hg
    exact hf hg.symm
  have hint : IsIntegral k0 x := IsAlgebraic.isIntegral ⟨g, hg0, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hx]⟩
  exact (ConstantSubfieldClosure.mem_iff p x).2 (ConstantSubfieldClosure.closed p x hint)

end ConstantCoefficientRoots

theorem polynomial_ne_zero_at_nonconstant : PolynomialNeZeroAtNonconstant := by
  intro p _ K _ D _ t ht Q hQ hc h0
  exact ht (ConstantCoefficientRoots.root p Q hQ hc t h0)

theorem variable_not_constant : VariableNotConstant := by
  intro p _ h
  obtain ⟨n, hn, h⟩ := h
  have hp : p.Prime := Fact.out
  have h1 : (RatFunc.X : RatFunc (ZMod p)) ^ (p ^ n) = RatFunc.X := by
    apply (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective
    rw [map_pow]
    exact h
  rw [← RatFunc.algebraMap_X, ← map_pow] at h1
  have h2 := RatFunc.algebraMap_injective (ZMod p) h1
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h3
  have := Nat.one_lt_pow (by omega : n ≠ 0) hp.one_lt
  omega

theorem poly_over_constants_ne_zero_at_nonconstant : PolyOverConstantsNeZeroAtNonconstant := by
  intro p _ F _ _ y hy R _ ψ P hP hψ h0
  apply hy
  refine ConstantCoefficientRoots.root p _ ?_ ?_ y h0
  · intro hz
    have := congrArg (fun f => Polynomial.coeff f P.natDegree) hz
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single P.natDegree (fun b _ hb => if_neg hb)
      (fun h => absurd (Polynomial.natDegree_mem_support_of_nonzero hP) h), if_pos rfl] at this
    exact (hψ _ (Polynomial.leadingCoeff_ne_zero.2 hP)).1 this
  · intro n
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun h => absurd hn h), if_pos rfl]
      exact (hψ n (Polynomial.mem_support_iff.1 hn)).2
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (h : b = n) => hn (h ▸ hb)))]
      exact ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩

end G
end PadicSections
