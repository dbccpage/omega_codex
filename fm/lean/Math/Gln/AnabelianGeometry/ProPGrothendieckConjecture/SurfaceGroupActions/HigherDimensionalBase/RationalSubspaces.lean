import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.EchelonSpecialisation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical

theorem rational_subspaces_of_separatelyRationalIsRational : SmallSetProperties → SeparatelyRationalIsRational → RLD := by
  intro hS hE k _ _ _ _ d n _ J hJ
  obtain ⟨-, s2, s3, s4, -⟩ := hS k d
  letI : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  have h : ∀ x : n × n, ∃ f g : MvPolynomial (Fin d) k, g ≠ 0 ∧
      IsSmallSet d {y | reducedEchelonMatrix (J y) x.1 x.2 * eval y g ≠ eval y f} := by
    intro x
    refine hE k d (fun y => reducedEchelonMatrix (J y) x.1 x.2) fun i y => ?_
    obtain ⟨m, v, hv⟩ := hJ i y
    obtain ⟨g, Q, hg, hQ⟩ := reducedEchelonMatrix_specialises (F := k) v
    refine ⟨Q x.1 x.2, g, hg, ?_⟩
    filter_upwards [hv, (Polynomial.finite_setOfPred_isRoot hg).compl_mem_cofinite] with a h1 h2
    rw [h1]
    exact hQ (Polynomial.evalRingHom a) h2 x.1 x.2
  choose f g hg hf using h
  refine ⟨Fintype.card n, fun b i => f ((Fintype.equivFin n).symm b, i) *
    ∏ x ∈ Finset.univ.erase ((Fintype.equivFin n).symm b, i), g x, ?_⟩
  refine s2 _ _ ?_ (s3 (Option (n × n)) (fun o => o.elim {y | eval y (∏ x, g x) = 0}
    fun x => {y | reducedEchelonMatrix (J y) x.1 x.2 * eval y (g x) ≠ eval y (f x)}) ?_)
  · intro y hy
    by_contra hn
    simp only [Set.mem_iUnion, not_exists] at hn
    have h0 : eval y (∏ x, g x) ≠ 0 := hn none
    have h1 : ∀ x : n × n, reducedEchelonMatrix (J y) x.1 x.2 * eval y (g x) = eval y (f x) :=
      fun x => not_not.1 (hn (some x))
    refine hy ((eq_span_mul_reducedEchelonMatrix (J y) _ (Fintype.equivFin n).symm.surjective _ h0).trans ?_)
    congr 2
    funext b i
    rw [map_mul, ← h1, ← Finset.mul_prod_erase _ g
      (Finset.mem_univ ((Fintype.equivFin n).symm b, i)), map_mul]
    ring
  · rintro (_ | x)
    · exact s4 _ (Finset.prod_ne_zero_iff.2 fun x _ => hg x)
    · exact hf x
end ProPGrothendieck.SurfaceActionLimitTower.M
