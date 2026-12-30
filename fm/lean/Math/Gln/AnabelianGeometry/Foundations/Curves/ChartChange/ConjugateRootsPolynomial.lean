import Mathlib
noncomputable section
open Polynomial
namespace PadicSections.G.LocalCurveModels
section D
variable {κ : Type} [Field κ] (l : ℕ) [Fact l.Prime] [CharP κ l]

def IsConjugateOverPrimeField (x s : κ) : Prop :=
  letI : Algebra (ZMod l) κ := ZMod.algebra κ l
  minpoly (ZMod l) x = minpoly (ZMod l) s

theorem LtL_B_fin (hint : ∀ s : κ, IsIntegral ℤ s) {S : Set κ} (hS : S.Finite) :
    {x | ∃ s ∈ S, IsConjugateOverPrimeField l x s}.Finite := by
  letI : Algebra (ZMod l) κ := ZMod.algebra κ l
  have hi : ∀ s : κ, IsIntegral (ZMod l) s := fun s => (hint s).tower_top
  refine (hS.biUnion fun s _ => (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (minpoly.ne_zero (hi s)) : (minpoly (ZMod l) s).map (algebraMap (ZMod l) κ) ≠ 0))).subset ?_
  rintro x ⟨s, hs, hx⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨s, hs, ?_⟩
  unfold IsConjugateOverPrimeField at hx
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, ← hx]
  exact minpoly.aeval _ _

theorem LtL_B_main (hint : ∀ s : κ, IsIntegral ℤ s) (S : Finset κ) :
    ∃ Q : ℤ[X], Q.Monic ∧ 0 < Q.natDegree ∧ Q.coeff 0 = 0 ∧ (∀ s ∈ S, (Q.map (Int.castRingHom κ)).eval s = 0) ∧
      ∀ x, (Q.map (Int.castRingHom κ)).eval x = 0 → x = 0 ∨ ∃ s ∈ S, IsConjugateOverPrimeField l x s := by
  letI : Algebra (ZMod l) κ := ZMod.algebra κ l
  have hi : ∀ s : κ, IsIntegral (ZMod l) s := fun s => (hint s).tower_top
  set P : (ZMod l)[X] := ∏ s ∈ S, minpoly (ZMod l) s with hP
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => minpoly.monic (hi s)
  obtain ⟨Q1, hQ1, -, hQ1m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts P).2 (Polynomial.map_surjective (Int.castRingHom (ZMod l)) ZMod.intCast_surjective P)) hPm
  have hmap : Q1.map (Int.castRingHom κ) = P.map (algebraMap (ZMod l) κ) := by
    rw [← hQ1, Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hev : ∀ x, (Q1.map (Int.castRingHom κ)).eval x = ∏ s ∈ S, aeval x (minpoly (ZMod l) s) := by
    intro x; rw [hmap, Polynomial.eval_map_algebraMap, hP, map_prod]
  refine ⟨X * Q1, Polynomial.monic_X.mul hQ1m, ?_, by simp, ?_, ?_⟩
  · rw [Polynomial.monic_X.natDegree_mul hQ1m, Polynomial.natDegree_X]; omega
  · intro s hs
    rw [Polynomial.map_mul, Polynomial.eval_mul, hev, Finset.prod_eq_zero hs (minpoly.aeval _ _), mul_zero]
  · intro x hx
    rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X, Polynomial.eval_X, hev] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl h
    · obtain ⟨s, hs, h0⟩ := Finset.prod_eq_zero_iff.1 h
      exact Or.inr ⟨s, hs, (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hi s)) h0 (minpoly.monic (hi s))).symm⟩
end D
end PadicSections.G.LocalCurveModels
