import Mathlib

noncomputable section

namespace PadicSections
namespace K

universe u

def S4AlgP1_sh {ι E : Type u} [CommRing E] [DecidableEq ι] (i0 : ι) (c : E) :
    MvPolynomial ι E →ₐ[E] MvPolynomial ι E :=
  MvPolynomial.aeval (fun i => if i = i0 then MvPolynomial.X i + MvPolynomial.C c else MvPolynomial.X i)

theorem S4AlgP1_sh_comp {ι E : Type u} [CommRing E] [DecidableEq ι] (i0 : ι) (c d : E) :
    (S4AlgP1_sh i0 c).comp (S4AlgP1_sh i0 d) = S4AlgP1_sh i0 (c + d) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : i = i0
  · subst h
    simp [S4AlgP1_sh, map_add, add_assoc]
  · simp [S4AlgP1_sh, h]

theorem S4AlgP1_sh_zero {ι E : Type u} [CommRing E] [DecidableEq ι] (i0 : ι) :
    S4AlgP1_sh i0 (0 : E) = AlgHom.id E _ := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : i = i0
  · subst h; simp [S4AlgP1_sh]
  · simp [S4AlgP1_sh]

def MvPolynomialShiftEquiv {ι E : Type u} [CommRing E] [DecidableEq ι] (i0 : ι) :
    MvPolynomial ι E ≃ₐ[E] MvPolynomial ι E :=
  AlgEquiv.ofAlgHom (S4AlgP1_sh i0 1) (S4AlgP1_sh i0 (-1))
    (by rw [S4AlgP1_sh_comp, add_neg_cancel, S4AlgP1_sh_zero])
    (by rw [S4AlgP1_sh_comp, neg_add_cancel, S4AlgP1_sh_zero])

theorem S4AlgP1_aut (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] (a : Om)
    (ha : Transcendental ℚ a) :
    ∃ σ : Om ≃+* Om, σ a ≠ a ∧ ∀ z : Om, IsAlgebraic ℚ z → σ z = z := by
  classical
  let E := algebraicClosure ℚ Om
  have : Algebra.IsAlgebraic ℚ E := algebraicClosure.isAlgebraic ℚ Om
  have haE : Transcendental E a := fun h => ha (h.restrictScalars ℚ)
  have hs : AlgebraicIndepOn E id ({a} : Set Om) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff (⟨a, rfl⟩ : ({a} : Set Om))]
    exact haE
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → Om) ht
  let i0 : t := ⟨a, hst rfl⟩
  let e : Algebra.adjoin E (Set.range ((↑) : t → Om)) ≃+* Algebra.adjoin E (Set.range ((↑) : t → Om)) :=
    (ht.1.aevalEquiv.symm.trans ((MvPolynomialShiftEquiv i0).trans ht.1.aevalEquiv)).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Om Om e, ?_, ?_⟩
  · have h1 : a = algebraMap (Algebra.adjoin E (Set.range ((↑) : t → Om))) Om
        (ht.1.aevalEquiv (MvPolynomial.X i0)) := by
      rw [AlgebraicIndependent.algebraMap_aevalEquiv]; simp [i0]
    have h2 : IsAlgClosure.equivOfEquiv Om Om e a = a + 1 := by
      conv_lhs => rw [h1]
      rw [IsAlgClosure.equivOfEquiv_algebraMap]
      simp [e, MvPolynomialShiftEquiv, S4AlgP1_sh, i0]
    rw [h2]; simp
  · intro z hz
    have hzE : z ∈ E := mem_algebraicClosure_iff.2 hz
    have h1 : z = algebraMap (Algebra.adjoin E (Set.range ((↑) : t → Om))) Om
        (algebraMap E _ ⟨z, hzE⟩) := rfl
    conv_lhs => rw [h1]
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    have h3 : e (algebraMap E _ ⟨z, hzE⟩) = algebraMap E _ ⟨z, hzE⟩ :=
      (ht.1.aevalEquiv.symm.trans ((MvPolynomialShiftEquiv i0).trans ht.1.aevalEquiv)).commutes _
    rw [h3]; rfl

end K
end PadicSections

end
