import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.DegreeJetStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

namespace PadicSections
namespace G

open PadicSections.B

theorem vanishingDegreeCount_holds : VanishingDegreeCount := by
  intro k F _ _ _ _ hF N n G₀ Q w f hf hfL hdeg hQ0 hw0 hQinj hQw hQv hwv
  classical
  obtain ⟨-, hU, hDiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨D, hD⟩ := hDiv f hf
  have hD0 : HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero k F hF D ⟨f, hf, hD⟩
  have hInL : InL G₀ f := PadicSections.V.inL_of_mem_LSp₂ hfL
  have hord : ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ m : ℤ,
      V.1.valuation f ≤ V.1.valuation t ^ m → m ≤ D V := by
    intro V t ht m h
    rw [hD V t ht] at h
    exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).1 h
  set P : HDiv k F := (n : ℤ) • ∑ j, Finsupp.single (Q j) (1 : ℤ) + Finsupp.single w 1 with hP
  have hPQ : ∀ j, P (Q j) = n := by
    intro j
    have hi : ∀ i, (Q i = Q j ↔ i = j) := fun i =>
      ⟨fun h => by_contra fun hne => hQinj i j hne h, fun h => h ▸ rfl⟩
    have hwj : ¬ w = Q j := fun h => hQw j h.symm
    simp [P, Finsupp.single_apply, hi, hwj]
  have hPw : P w = 1 := by
    have hi : ∀ i, ¬ Q i = w := hQw
    simp [P, Finsupp.single_apply, hi]
  have hPo : ∀ V, (∀ j, Q j ≠ V) → w ≠ V → P V = 0 := by
    intro V hV hwV
    simp [P, Finsupp.single_apply, hV, hwV]
  have hge : ∀ V, P V ≤ D V + G₀ V := by
    intro V
    obtain ⟨t, ht⟩ := hU V
    have hG : -(G₀ V) ≤ D V := hord V t ht _ (hInL V t ht)
    by_cases hV : ∃ j, Q j = V
    · obtain ⟨j, rfl⟩ := hV
      rw [hPQ j, hQ0 j, add_zero]
      refine hord _ t ht n ?_
      rw [zpow_natCast]
      exact hQv j t ht
    · push Not at hV
      by_cases hwV : w = V
      · subst hwV
        rw [hPw, hw0, add_zero]
        exact hord _ t ht 1 (by rw [zpow_one]; exact ht.2 _ hwv)
      · rw [hPo V hV hwV]
        omega
  set X : HDiv k F := D + G₀ - P with hX
  have hX0 : ∀ V, 0 ≤ X V := by
    intro V
    have := hge V
    simp only [X, Finsupp.sub_apply, Finsupp.add_apply]
    omega
  have hds : ∀ V : HPlace k F, degHom k F (Finsupp.single V 1) = 1 := by
    intro V
    change HDiv.deg _ = 1
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg1 V]
    simp
  have hdegP : HDiv.deg P = (n : ℤ) * N + 1 := by
    change degHom k F P = _
    simp [P, map_add, map_zsmul, map_sum, hds]
  have hdegX : HDiv.deg X = 0 := by
    change degHom k F X = 0
    simp only [X, map_sub, map_add]
    change HDiv.deg D + HDiv.deg G₀ - HDiv.deg P = 0
    rw [hD0, hdeg, hdegP]
    ring
  have hXz : X = 0 := by
    have h1 : ∑ V ∈ X.support, X V = 0 := by
      have h := hdegX
      unfold HDiv.deg Finsupp.sum at h
      simpa [hdeg1] using h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun V _ => hX0 V)] at h1
    ext V
    by_cases hV : V ∈ X.support
    · exact h1 V hV
    · simpa using hV
  have hDT : D = P - G₀ := by
    ext V
    have := congrArg (fun Y : HDiv k F => Y V) hXz
    simp only [X, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [Finsupp.sub_apply]
    omega
  intro V t ht
  rw [hD V t ht, hDT]

end G
end PadicSections
