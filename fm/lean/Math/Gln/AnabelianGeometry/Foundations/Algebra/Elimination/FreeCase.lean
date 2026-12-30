import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.NonprincipalPrimeConstant

namespace PadicSections
namespace G

open Polynomial

theorem e1Free_holds : E1Free := by
  intro K _ r Q hQ hnp j
  classical
  let S := {i : Fin r // i ≠ j}
  let φ : MvPolynomial (Fin r) K ≃+* Polynomial (MvPolynomial S K) :=
    ((MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe j).symm).trans
      (MvPolynomial.optionEquivLeft K S)).toRingEquiv
  have hQP : Q = (Q.map φ).comap φ := (Ideal.comap_map_of_bijective φ φ.bijective).symm
  have hPp : (Q.map φ).IsPrime := Ideal.map_isPrime_of_equiv φ
  have hPnp : ¬ Submodule.IsPrincipal (Q.map φ) := by
    rintro ⟨⟨p, hp⟩⟩
    apply hnp
    refine ⟨⟨φ.symm p, ?_⟩⟩
    have h1 : Q = (Q.map φ).map φ.symm := by
      rw [Ideal.map_symm, ← hQP]
    rw [h1]
    change Ideal.map φ.symm (Q.map φ) = Ideal.span {φ.symm p}
    rw [hp]
    change Ideal.map φ.symm (Ideal.span {p}) = _
    rw [Ideal.map_span, Set.image_singleton]
  obtain ⟨c, hc0, hcP⟩ := e1FreeA_key (Q.map φ) hPp hPnp
  have hform : φ.symm (C c) = MvPolynomial.rename Subtype.val c := by
    simp only [φ]
    change MvPolynomial.rename (Equiv.optionSubtypeNe j) ((MvPolynomial.optionEquivLeft K S).symm (C c)) = _
    rw [MvPolynomial.optionEquivLeft_symm_apply, Polynomial.aevalTower_C, MvPolynomial.rename_rename]
    rfl
  refine ⟨φ.symm (C c), ?_, ?_, ?_⟩
  · rw [hQP, Ideal.mem_comap, RingEquiv.apply_symm_apply]
    exact hcP
  · intro h0
    apply hc0
    have := congrArg φ h0
    rw [RingEquiv.apply_symm_apply, map_zero, C_eq_zero] at this
    exact this
  · rw [hform]
    intro hj
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ c hj)
    exact i.2 hi

end G
end PadicSections
