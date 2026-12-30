import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part45
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part46

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H
open scoped Pointwise Classical
theorem constantOfAtMostTwoPoles_of_ne_top (p1 : S.P1) (p2 : S.P2) : S.ForAllCurvesWithLayer fun p X V => p ≠ 2 → V ≠ ⊤ → V.toSubgroup.Normal → constantOfAtMostTwoPoles X V.toSubgroup := by
  intro p X V hp ok p3 nt nV
  obtain ⟨g, gV⟩ : ∃ g, g ∉ V := by
    by_contra o
    exact nt (SetLike.ext fun g => ⟨fun _ => trivial, fun _ => by_contra fun n => o ⟨g, n⟩⟩)
  have pr := fun W w => ((p1 p X V hp ok).1 W w).1
  constructor
  · intro A B s t ψ pA pB dAB fψ reg hA hB
    obtain ⟨Q, W, ι, e, ds, cov⟩ := exists_place_in_each_orbit V.toSubgroup dAB
    choose s' pa using fun q => pr _ (ds q).1
    have e0 : W (ι 0) = A := congrFun e 0
    have e1 : W (ι 1) = B := congrFun e 1
    refine eq_const_of_fixed_of_twoPoles p1 p2 hp ok V p3 nV gV ds cov pa fψ (y := ι 0) (z := ι 1) fun q => ?_
    by_cases c0 : q = ι 0
    · subst c0
      refine mul_zpow_mem_of_le₂ (pa _) (n := 1) ((mul_zpow_mem_iff_of_two_parameters (e0.symm ▸ pA) (pa _) 1).1 (by rw [zpow_one, e0]; exact hA)) ?_
      rw [Pi.add_apply, Pi.single_eq_same]
      exact le_add_of_nonneg_right (pi_single_one_nonneg (ι 1) (ι 0))
    by_cases c1 : q = ι 1
    · subst c1
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne c0, zero_add]
      exact (mul_zpow_mem_iff_of_two_parameters (e1.symm ▸ pB) (pa _) 1).1 (by rw [zpow_one, e1]; exact hB)
    · rw [Pi.add_apply, Pi.single_eq_of_ne c0, Pi.single_eq_of_ne c1, add_zero, zpow_zero, mul_one]
      refine reg _ ⟨(ds q).1, fun i γ u o => ?_⟩
      rw [← congrFun e i] at o
      have := (ds _).2 _ γ u o
      fin_cases i
      exacts [c0 this.symm, c1 this.symm]
  · intro A s ψ pA fψ reg hA
    obtain ⟨Q, W, ι, e, ds, cov⟩ := exists_place_in_each_orbit V.toSubgroup (S := ![A]) (fun i => ⟨by fin_cases i; exact pA.1, fun j _ _ _ => Subsingleton.elim _ _⟩)
    choose s' pa using fun q => pr _ (ds q).1
    have e0 : W (ι 0) = A := congrFun e 0
    refine eq_const_of_fixed_of_twoPoles p1 p2 hp ok V p3 nV gV ds cov pa fψ (y := ι 0) (z := ι 0) fun q => ?_
    by_cases c0 : q = ι 0
    · subst c0
      rw [Pi.add_apply, Pi.single_eq_same]
      exact (mul_zpow_mem_iff_of_two_parameters (e0.symm ▸ pA) (pa _) (1 + 1)).1 (by rw [e0]; exact_mod_cast hA)
    · rw [Pi.add_apply, Pi.single_eq_of_ne c0, add_zero, zpow_zero, mul_one]
      refine reg _ ⟨(ds q).1, fun i γ u o => ?_⟩
      rw [← congrFun e i] at o
      have := (ds _).2 _ γ u o
      fin_cases i
      exact c0 this.symm
theorem canonicalEmbedding_of (p1 : S.P1) (p2 : S.P2) (x1 : X.X1) : X.X9 := fun p Y V hp ok p3 nt nV => wronskian_unit_and_fixed_mem_adjoin_form_ratios p1 p2 x1 p Y V hp ok (constantOfAtMostTwoPoles_of_ne_top p1 p2 p Y V hp ok p3 nt nV)
end ProPGrothendieck.CurveTowers.W
