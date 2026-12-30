import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.RankOne
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.InertiaNormal
import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.CyclicTraceNorm

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_closureAut_pow_apply_eq_of_forall_isIntegral (hint : ∀ a : A, IsIntegral E a) (g : GaloisClosureAutGroup E A) (y : A) :
    ∃ m : ℕ, 1 ≤ m ∧ (g ^ m) y = y := by
  classical
  have hfin : ((minpoly E y).rootSet A).Finite := Polynomial.rootSet_finite _ _
  have : Finite ((minpoly E y).rootSet A) := hfin.to_subtype
  have hmem : ∀ i : ℕ, (g ^ i) y ∈ (minpoly E y).rootSet A := by
    intro i
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (hint y), ?_⟩
    rw [Polynomial.aeval_algHom_apply (g ^ i), minpoly.aeval, map_zero]
  have key : ∀ a b : ℕ, a < b → (g ^ a) y = (g ^ b) y → ∃ m : ℕ, 1 ≤ m ∧ (g ^ m) y = y := by
    intro a b hab he
    refine ⟨b - a, by omega, ?_⟩
    apply (g ^ a).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, he]
  obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨(g ^ i) y, hmem i⟩ : (minpoly E y).rootSet A))
  have he' : (g ^ a) y = (g ^ b) y := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h he'
  · exact key b a h he'.symm

theorem valuation_pow_apply_lt_one_iff_of_fixes {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hf : FixesValuationSubring g W) (j : ℕ)
    (x : A) : W.valuation ((g ^ j) x) < 1 ↔ W.valuation x < 1 :=
  val_lt_map (fixesValuationSubring_pow hf j) x

theorem valuation_prod_range_succ_lt_one (W : ValuationSubring A) (f : ℕ → A) (hf : ∀ j, W.valuation (f j) < 1) :
    ∀ m : ℕ, W.valuation (∏ j ∈ Finset.range (m + 1), f j) < 1
  | 0 => by rw [Finset.prod_range_one]; exact hf 0
  | m + 1 => by
      rw [Finset.prod_range_succ, map_mul]
      calc W.valuation (∏ j ∈ Finset.range (m + 1), f j) * W.valuation (f (m + 1))
          ≤ W.valuation (∏ j ∈ Finset.range (m + 1), f j) * 1 := by
            gcongr; exact (hf (m + 1)).le
        _ < 1 := by rw [mul_one]; exact valuation_prod_range_succ_lt_one W f hf m

theorem closureAut_apply_prod_orbit (g : GaloisClosureAutGroup E A) (y : A) (m : ℕ) (hm : (g ^ m) y = y) :
    g (∏ j ∈ Finset.range m, (g ^ j) y) = ∏ j ∈ Finset.range m, (g ^ j) y := by
  rw [map_prod]
  have h1 : ∀ j, g ((g ^ j) y) = (g ^ (j + 1)) y := fun j => (algEquiv_pow_succ_apply g j y).symm
  simp only [h1]
  exact prod_range_shift_of_eq (fun j => (g ^ j) y) m (by simp [hm])

end G
end PadicSections
