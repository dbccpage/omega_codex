import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.IrreducibleFactorSum

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem rootCountSummedOverFactors_holds : RootCountSummedOverFactors := by
  classical
  intro p l _ K _ D hR hOm m b
  have hEv := hR.2.2.1
  have hRi := hR.2.2.2.1
  have hcommon : ∀ T : Finset D.Om, ∃ i2, ∀ z ∈ T, z ∈ D.R i2 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert z T hz ih =>
      obtain ⟨i1, h1⟩ := ih
      obtain ⟨i2, h2⟩ := hEv.2.1 z
      refine ⟨max i1 i2, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hEv.1 (le_max_right _ _) h2
      · exact hEv.1 (le_max_left _ _) (h1 y hy)
  suffices H : ∀ d, ∀ P : D.Om[X], P.natDegree = d → P.Monic →
      (∀ n, P.coeff n ∈ HE.LevelCompositumField l D m b) → P.Separable → ∀ i0, (∀ n, P.coeff n ∈ D.R i0) →
      ∃ N, HE.OpenNormalIn (HE.GLa l D m b) N ∧ ∃ f : HE.GK K → ℕ,
        (∀ g ∈ HE.GLa l D m b, ∀ h ∈ HE.GLa l D m b, g⁻¹ * h ∈ N → f g = f h) ∧
        HE.AA D fun u => ∀ g ∈ HE.GLa l D m b, ∀ n, HE.Fr p g u n →
          f g = (HE.EvaluatedRootsInFiniteField p D i0 u P n).ncard by
    intro P hm hL hs i0 hi0
    exact H _ P rfl hm hL hs i0 hi0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro P hd hm hL hs i0 hi0
  by_cases hd0 : d = 0
  · have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hm (hd.trans hd0)
    obtain ⟨N, hN, -⟩ := hRi m b X ⟨X, monic_X, irreducible_X, separable_X, by simp⟩ 0
      (fun n => by rw [coeff_X]; split_ifs <;> simp [one_mem, zero_mem])
    refine ⟨N, hN, fun _ => 0, fun _ _ _ _ _ => rfl, ?_⟩
    obtain ⟨S, hSf, hS⟩ := hEv.2.2.2.2 i0
    refine ⟨S, hSf, fun u hu hbu g _ n _ => ?_⟩
    obtain ⟨h1, hh, -⟩ := hS u hu hbu
    have e0 := ev_zero_of_add D i0 u hh
    have hev1 : HE.evPoly D i0 u 1 = 1 := by
      ext k
      rw [HE.evPoly, coeff_sum_support_monomial _ _ e0, coeff_one, coeff_one]
      split_ifs <;> simp [h1, e0]
    have : HE.EvaluatedRootsInFiniteField p D i0 u P n = ∅ := by
      rw [hP1]; ext y
      simp [HE.EvaluatedRootsInFiniteField, hev1]
    rw [this, Set.ncard_empty]
  · obtain ⟨P', hP'⟩ : ∃ P' : Polynomial (HE.LevelCompositumField l D m b), P'.map (HE.LevelCompositumField l D m b).subtype = P :=
      (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hL n⟩, rfl⟩)
    have hinjL : Function.Injective ((HE.LevelCompositumField l D m b).subtype) := Subtype.val_injective
    have hdeg' : P'.natDegree = d := by rw [← hd, ← hP', natDegree_map_eq_of_injective hinjL]
    have hm' : P'.Monic := by
      show P'.leadingCoeff = 1
      apply hinjL
      rw [← leadingCoeff_map_of_injective hinjL, hP', hm.leadingCoeff, map_one]
    have hnu : ¬ IsUnit P' := fun hu => hd0 (by rw [← hdeg']; exact natDegree_eq_zero_of_isUnit hu)
    obtain ⟨Q, hQm, hQi, hQd⟩ := Polynomial.exists_monic_irreducible_factor P' hnu
    obtain ⟨R', hR'⟩ := hQd
    have hRm : R'.Monic := hQm.of_mul_monic_left (hR' ▸ hm')
    have hQdeg : Q.natDegree ≠ 0 := fun h =>
      hQi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hQm h]; exact isUnit_one)
    have hRdeg : R'.natDegree < d := by
      rw [← hdeg', hR', hQm.natDegree_mul hRm]; omega
    set Qm := Q.map (HE.LevelCompositumField l D m b).subtype with hQmdef
    set Rm := R'.map (HE.LevelCompositumField l D m b).subtype with hRmdef
    have hPQR : P = Qm * Rm := by rw [← hP', hR', Polynomial.map_mul]
    have hsQ : Qm.Separable := (hPQR ▸ hs).of_mul_left
    have hsR : Rm.Separable := (hPQR ▸ hs).of_mul_right
    have hQsep : Q.Separable := (separable_map _).1 hsQ
    obtain ⟨i2, hi2⟩ := hcommon (Qm.support.image Qm.coeff ∪ Rm.support.image Rm.coeff)
    set i1 := max i0 i2 with hi1
    have hcoef : ∀ A : D.Om[X], (∀ n, n ∈ A.support → A.coeff n ∈ D.R i2) →
        ∀ n, A.coeff n ∈ D.R i1 := by
      intro A hA n
      by_cases hn : n ∈ A.support
      · exact hEv.1 (le_max_right _ _) (hA n hn)
      · rw [notMem_support_iff.1 hn]; exact zero_mem _
    have hQ1 : ∀ n, Qm.coeff n ∈ D.R i1 := hcoef Qm fun n hn =>
      hi2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
    have hR1 : ∀ n, Rm.coeff n ∈ D.R i1 := hcoef Rm fun n hn =>
      hi2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
    have hP1 : ∀ n, P.coeff n ∈ D.R i1 := fun n => hEv.1 (le_max_left _ _) (hi0 n)
    obtain ⟨NQ, hNQ, nu, hnu, SQ, hSQf, hSQ⟩ := hRi m b Qm ⟨Q, hQm, hQi, hQsep, rfl⟩ i1 hQ1
    obtain ⟨NR, hNR, fR, hfR, SR, hSRf, hSR⟩ := ih _ hRdeg Rm
      (natDegree_map_eq_of_injective hinjL _) (hRm.map _)
      (fun n => by rw [hRmdef, coeff_map]; exact (R'.coeff n).2) hsR i1 hR1
    obtain ⟨Ss, hSsf, hSs⟩ := rc1SepEv_holds p l K D hR P hs i1 hP1
    obtain ⟨S1, hS1f, hS1⟩ := hEv.2.2.2.2 i1
    obtain ⟨S0, hS0f, hS0⟩ := hEv.2.2.2.2 i0
    refine ⟨NQ ⊓ NR, ⟨inf_le_left.trans hNQ.1, by rw [Subgroup.coe_inf]; exact hNQ.2.1.inter hNR.2.1,
      fun g hg x hx => ⟨hNQ.2.2 g hg x hx.1, hNR.2.2 g hg x hx.2⟩⟩, fun g => nu g + fR g,
      fun g hg h hh' hgh => by show nu g + fR g = nu h + fR h; rw [hnu g hg h hh' hgh.1, hfR g hg h hh' hgh.2], ?_⟩
    refine ⟨SQ ∪ SR ∪ Ss ∪ S1 ∪ S0,
      (((hSQf.union hSRf).union hSsf).union hS1f).union hS0f, ?_⟩
    intro u hu hbu g hg n hFr
    simp only [Set.mem_union, not_or] at hbu
    obtain ⟨⟨⟨⟨hq, hr⟩, hs'⟩, h1'⟩, h0'⟩ := hbu
    obtain ⟨e1, eh, -⟩ := hS1 u hu h1'
    obtain ⟨-, -, -, emono, -⟩ := hS0 u hu h0'
    have e0 := ev_zero_of_add D i1 u eh
    have e0' : D.ev i0 u 0 = 0 := by rw [← emono i1 (le_max_left _ _) 0 (zero_mem _), e0]
    have hPeq : HE.evPoly D i0 u P = HE.evPoly D i1 u P := by
      ext k
      rw [HE.evPoly, HE.evPoly, coeff_sum_support_monomial _ _ e0', coeff_sum_support_monomial _ _ e0,
        emono i1 (le_max_left _ _) _ (hi0 k)]
    have hmul := evPoly_mul_of_coeff_mem D i1 u (evalRingHomAtPlace D i1 u e1 eh e0) (fun z => rfl) e0 Qm Rm hQ1 hR1
    have hsepE := hSs u hu hs'
    rw [hPQR, hmul] at hsepE
    have hQne : HE.evPoly D i1 u Qm ≠ 0 := hsepE.of_mul_left.ne_zero
    have hRne : HE.evPoly D i1 u Rm ≠ 0 := hsepE.of_mul_right.ne_zero
    have hXs : HE.EvaluatedRootsInFiniteField p D i0 u P n = HE.EvaluatedRootsInFiniteField p D i1 u Qm n ∪ HE.EvaluatedRootsInFiniteField p D i1 u Rm n := by
      ext y
      simp only [HE.EvaluatedRootsInFiniteField, Set.mem_union, Set.mem_setOf_eq]
      rw [hPeq, hPQR, hmul, eval_mul, mul_eq_zero]
      tauto
    have hdisj : Disjoint (HE.EvaluatedRootsInFiniteField p D i1 u Qm n) (HE.EvaluatedRootsInFiniteField p D i1 u Rm n) := by
      rw [Set.disjoint_left]
      rintro y ⟨-, hy1⟩ ⟨-, hy2⟩
      obtain ⟨a, b', hab⟩ := hsepE.isCoprime
      have := congrArg (eval y) hab
      simp [eval_add, eval_mul, hy1, hy2] at this
    rw [hXs, Set.ncard_union_eq hdisj (finite_setOf_pow_eq_and_eval_eq_zero p _ hQne n) (finite_setOf_pow_eq_and_eval_eq_zero p _ hRne n),
      ← hSQ u hu hq g hg n hFr, ← hSR u hu hr g hg n hFr]
end G
end PadicSections

end
