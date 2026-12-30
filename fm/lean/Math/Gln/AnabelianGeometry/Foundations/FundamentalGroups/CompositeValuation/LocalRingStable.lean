import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem map_algebraMap_polynomial_markedLineTower (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (gt : k' ≃+* k') (hT : FixesLineCoordinate l a ph)
    (hc : ∀ c, ph (cM l a c) = cM l a (gt c)) (P : k'[X]) :
    ph (algebraMap _ (MarkedLineTower l a) (algebraMap k'[X] (RatFunc k') P)) =
      algebraMap _ (MarkedLineTower l a) (algebraMap k'[X] (RatFunc k') (P.map (gt : k' →+* k'))) := by
  induction P using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_C]; exact hc c
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq, map_add, map_add]
  | monomial m c ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, map_mul, map_mul, ih, Polynomial.map_X,
      map_mul, map_mul, RatFunc.algebraMap_X]
    exact congrArg _ hT

theorem map_div_map_mem_projLinePointRing {F : Type} [Field F] (φ : F →+* F) (x : Option F) (hφx : ∀ bb, x = some bb → φ bb = bb)
    (P Q : F[X]) (hQ : Q ≠ 0)
    (h : algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q ∈ projLinePointRing x) :
    algebraMap F[X] (RatFunc F) (P.map φ) / algebraMap F[X] (RatFunc F) (Q.map φ) ∈ projLinePointRing x := by
  have hinj : Function.Injective (algebraMap F[X] (RatFunc F)) := IsFractionRing.injective _ _
  have hne : ∀ q : F[X], q ≠ 0 → algebraMap F[X] (RatFunc F) q ≠ 0 := fun q hq h0 =>
    hq (hinj (h0.trans (map_zero _).symm))
  have hQ' : Q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hQ
  cases x with
  | some bb =>
    obtain ⟨p, q, hq, he⟩ := h
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    refine ⟨p.map φ, q.map φ, ?_, ?_⟩
    · rw [eval_map, ← hφx bb rfl, Polynomial.eval₂_at_apply]
      intro h0; exact hq (φ.injective (h0.trans (map_zero φ).symm))
    · have hq0' : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hq0
      rw [div_eq_div_iff (hne _ hQ) (hne _ hq0)] at he
      rw [div_eq_div_iff (hne _ hQ') (hne _ hq0'), ← map_mul, ← map_mul] at *
      have he' := hinj he
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, he']
  | none =>
    rcases h with h | h
    · left
      have hP : P = 0 := by
        by_contra hP; exact div_ne_zero (hne _ hP) (hne _ hQ) h
      simp [hP]
    · right
      by_cases hP : P = 0
      · simp [hP]
      have hP' : P.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hP
      rw [RatFunc.intDegree_div (hne _ hP) (hne _ hQ)] at h
      rw [RatFunc.intDegree_div (hne _ hP') (hne _ hQ'), RatFunc.intDegree_polynomial,
        RatFunc.intDegree_polynomial, natDegree_map_eq_of_injective φ.injective,
        natDegree_map_eq_of_injective φ.injective, ← RatFunc.intDegree_polynomial,
        ← RatFunc.intDegree_polynomial]
      exact h

end HR
end G
end PadicSections
