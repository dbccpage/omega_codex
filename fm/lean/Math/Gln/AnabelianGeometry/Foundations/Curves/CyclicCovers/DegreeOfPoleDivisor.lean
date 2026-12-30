import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace G

open B

theorem poleDivisor_sub_eq_of_disjoint {k E : Type} [Field k] [Field E] [Algebra k E] (Z P : HDiv k E)
    (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hZP : ∀ V, Z V = 0 ∨ P V = 0) : O.DivisorPolePart₂ (Z - P) = P := by
  ext V
  simp only [O.DivisorPolePart₂, Finsupp.mapRange_apply, Finsupp.coe_sub, Pi.sub_apply]
  have h1 : 0 ≤ Z V := hZ V
  have h2 : 0 ≤ P V := hP V
  rcases hZP V with h | h <;> omega

theorem degreeEqPoleDegree_holds : DegreeEqPoleDegree := by
  intro k E _ _ _ _ hF z Z P m hZ hP hZP hdeg hm hdiv
  have hpole := poleDivisor_sub_eq_of_disjoint Z P hZ hP hZP
  have htr : Transcendental k z := by
    intro halg
    obtain ⟨c, rfl⟩ := hF.2.2 z halg
    have hPne : P ≠ 0 := by
      rintro rfl
      simp [HDiv.deg] at hdeg
      omega
    obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 hPne
    have hPV : P V ≠ 0 := by simpa using hV
    have hZV : Z V = 0 := (hZP V).resolve_right hPV
    obtain ⟨t, ht⟩ := K.exists_isUnif_of_isFunField₄ hF V
    have e := hdiv V t ht
    have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    simp only [Finsupp.coe_sub, Pi.sub_apply, hZV, zero_sub] at e
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, map_zero] at e
      exact zpow_ne_zero _ ht0 e.symm
    · rw [PadicSections.V.CPDeg1_vconst V hc] at e
      have e2 : V.1.valuation t ^ (-(P V)) = V.1.valuation t ^ (0 : ℤ) := by
        rw [← e, zpow_zero]
      have := zpow_right_injective₀ (zero_lt_iff.2 ht0) ht.1.ne e2
      omega
  obtain ⟨-, h2⟩ := (K.poleDegreeEqFieldDegree_holds k E hF z htr).2 (Z - P) hdiv
  rw [hpole, hdeg] at h2
  unfold FunctionFieldElementDegree
  exact_mod_cast h2

end G
end PadicSections
