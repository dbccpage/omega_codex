import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem separableOfCoprimeDegreeUnconditional_holds (q : ℕ) : SeparableOfCoprimeDegreeUnconditional.{u} q := by
  intro F E _ _ _ _ hq l hl hcop hrank
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hrank ▸ hl)
  refine ⟨fun x => ?_⟩
  have hx : IsIntegral F x := IsIntegral.of_finite F x
  have hirr := minpoly.irreducible hx
  obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible q hirr hq.ne_zero
  have hdvd := minpoly.degree_dvd hx
  rw [hrank] at hdvd
  rcases n with _ | n
  · rw [pow_zero, Polynomial.expand_one] at hgf
    change (minpoly F x).Separable
    rw [← hgf]; exact hg
  · exfalso
    have hdeg : (minpoly F x).natDegree = q ^ (n + 1) * g.natDegree := by
      rw [← hgf, Polynomial.natDegree_expand, mul_comm]
    have hql : q ∣ l :=
      dvd_trans (dvd_trans (dvd_pow_self q n.succ_ne_zero) (Dvd.intro _ hdeg.symm)) hdvd
    exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop.symm hql)

theorem formPullbackInjSeparableUnconditional_holds (q : ℕ) : FormPullbackInjSeparableUnconditional.{u} q := by
  intro k F E _ _ _ _ _ _ _ hfin hsep
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale k F E
  intro x y hxy
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := E) (KaehlerDifferential k F)
  apply h.equiv.injective
  simp only [TensorProduct.mk_apply, IsBaseChange.equiv_tmul, one_smul]
  exact hxy

end Z
end PadicSections
