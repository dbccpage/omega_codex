import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerTower.Adjoin

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O Polynomial

theorem kummerTower_adjoin_eq_top_and_minpoly_eq {l a : ℕ} {F E₁ E : Type*} [Field F] [Field E₁] [Field E] [Algebra F E₁]
    [Algebra E₁ E] [Algebra F E] [IsScalarTower F E₁ E] (ha : 1 ≤ a) (hl : 0 < l)
    (y : E) (g : E₁) (f : F) (hy : y ^ l = algebraMap E₁ E g)
    (hgf : g ^ (l ^ (a - 1)) = algebraMap F E₁ f)
    (h1 : Algebra.adjoin F {g} = ⊤) (h2 : Algebra.adjoin E₁ {y} = ⊤)
    (hdeg1 : Module.finrank F E₁ = l ^ (a - 1)) (hdeg2 : Module.finrank E₁ E = l) :
    Module.finrank F E = l ^ a ∧ Algebra.adjoin F {y} = ⊤ ∧
      IntermediateField.adjoin F {y} = ⊤ ∧ IsIntegral F y ∧
      (X ^ (l ^ a) - C f : F[X]) = minpoly F y := by
  have hdeg : Module.finrank F E = l ^ a := by
    rw [← Module.finrank_mul_finrank F E₁ E, hdeg1, hdeg2, ← pow_succ, Nat.sub_add_cancel ha]
  have hadj := adjoin_root_eq_top_of_tower y g l hy h1 h2
  have hfin : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hdeg]; positivity)
  obtain ⟨htop, hmin⟩ := adjoin_eq_top_and_natDegree_minpoly_eq_finrank y hadj hfin
  have hint : IsIntegral F y := IsIntegral.of_finite F y
  have hn0 : l ^ a ≠ 0 := by positivity
  have hqm : (X ^ (l ^ a) - C f : F[X]).Monic := monic_X_pow_sub_C f hn0
  have hqy : aeval y (X ^ (l ^ a) - C f : F[X]) = 0 := by
    have : y ^ (l ^ a) = algebraMap F E f := by
      have he : l ^ a = l * l ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      rw [he, pow_mul, hy, ← map_pow, hgf, ← IsScalarTower.algebraMap_apply]
    simp [this]
  have hdvd : minpoly F y ∣ (X ^ (l ^ a) - C f : F[X]) := minpoly.dvd F _ hqy
  refine ⟨hdeg, hadj, htop, hint, ?_⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hqm hdvd
    (by rw [natDegree_X_pow_sub_C, hmin, hdeg]))

theorem natCast_prime_pow_ne_zero_and_one_le {p l a : ℕ} (k : Type*) [Field k] [CharP k p] (hp : p.Prime) (hl : l.Prime)
    (hlp : l ≠ p) (hpl : p < l ^ a) : ((l ^ a : ℕ) : k) ≠ 0 ∧ 1 ≤ a := by
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_pow]
    refine pow_ne_zero _ fun h => ?_
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  · rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hpl; exact absurd hpl hp.ne_zero
    · exact h

theorem kummerTower_automorphism_holds : KummerAutomorphismExists := by
  intro p l a k F E₁ E _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ hl hlp hpl _ _ _ c hgen f hf hdeg
  obtain ⟨hnk, ha⟩ := natCast_prime_pow_ne_zero_and_one_le k hp hl hlp hpl
  letI : Algebra F E := ((algebraMap E₁ E).comp (algebraMap F E₁)).toAlgebra
  haveI : IsScalarTower F E₁ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k E x = algebraMap E₁ E (algebraMap F E₁ (algebraMap k F x))
    rw [← IsScalarTower.algebraMap_apply k F E₁, ← IsScalarTower.algebraMap_apply k E₁ E]
  obtain ⟨hdE, _, hg, hint, hmin⟩ := kummerTower_adjoin_eq_top_and_minpoly_eq ha hl.pos c.y c.f f c.pow hf hgen c.gen hdeg c.deg
  have hfin : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hdE]; exact pow_pos hl.pos a)
  have : NeZero ((l ^ a : ℕ) : k) := ⟨hnk⟩
  obtain ⟨ze, hz⟩ := IsAlgClosed.exists_root (cyclotomic (l ^ a) k)
    (degree_cyclotomic_pos (l ^ a) k (pow_pos hl.pos a)).ne'
  have hze : IsPrimitiveRoot ze (l ^ a) := isRoot_cyclotomic_iff.1 hz
  let pb := IntermediateField.adjoin.powerBasis hint
  have hroot : aeval (algebraMap k E ze * c.y) (minpoly F pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, ← hmin]
    have hy : c.y ^ (l ^ a) = algebraMap F E f := by
      have := (aeval_eq_zero_of_dvd_aeval_eq_zero (dvd_of_eq hmin.symm) (minpoly.aeval F c.y))
      simpa [sub_eq_zero] using this
    rw [map_sub, aeval_C, map_pow, aeval_X, mul_pow, ← map_pow, hze.pow_eq_one, map_one, one_mul,
      hy, sub_self]
  let φ0 := pb.lift (algebraMap k E ze * c.y) hroot
  let φ : E →ₐ[F] E := φ0.comp ((IntermediateField.equivOfEq hg).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := F) (E := E)).symm.toAlgHom)
  have hφ : φ c.y = algebraMap k E ze * c.y := by
    have he : (IntermediateField.equivOfEq hg).symm
        ((IntermediateField.topEquiv (F := F) (E := E)).symm c.y) = pb.gen := by
      rw [IntermediateField.adjoin.powerBasis_gen]; rfl
    change φ0 ((IntermediateField.equivOfEq hg).symm
        ((IntermediateField.topEquiv (F := F) (E := E)).symm c.y)) = _
    rw [he]
    exact pb.lift_gen _ hroot
  refine ⟨ze, hze, φ.restrictScalars k, (AlgHom.bijective φ).2, fun x => φ.commutes x, hφ⟩

end G
end PadicSections
