import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

universe u

namespace PadicSections
namespace K

open B V

theorem divisorMovingLemma_of_riemannRochLargeDegree : PadicSections.V.CurveBasicProperties.{u} → RiemannRochLargeDegree.{u} → PadicSections.V.DivisorMovingLemma₂.{u} := by
  classical
  intro hBase hRRs k F _ _ _ _ hFF D S
  obtain ⟨⟨g, hg⟩, -, hDiv, -, hInf, hDeg1, -⟩ := hBase k F hFF
  rcases S.eq_empty_or_nonempty with hS | ⟨V0, hV0⟩
  · refine ⟨1, 0, one_ne_zero, fun V t _ => by simp, ?_⟩
    intro V hV; simp [hS] at hV
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset S
  set m : ℤ := ((2 * (g : ℤ) - HDiv.deg D + 1).toNat : ℤ) with hm
  set A : HDiv k F := D + Finsupp.single P m with hA
  have hdegA : HDiv.deg A = HDiv.deg D + m := by
    rw [hA, CPMove_deg_add, CPMove_deg_single, hDeg1]; simp
  have hm2 : 2 * (g : ℤ) - HDiv.deg D + 1 ≤ m := by rw [hm]; omega
  have hlt : ∀ V ∈ S, ¬ LSp A ≤ LSp (A - Finsupp.single V 1) := by
    intro V _ hle
    have e1 := hRRs k F hFF g hg A (by omega)
    have hdV : HDiv.deg (A - Finsupp.single V 1) = HDiv.deg A - 1 := by
      rw [CPMove_deg_sub, CPMove_deg_single, hDeg1]; simp
    have e2 := hRRs k F hFF g hg (A - Finsupp.single V 1) (by omega)
    rw [hdV] at e2
    have := (hg.1 (A - Finsupp.single V 1)).1
    have := Submodule.finrank_mono hle
    omega
  let q : S → Submodule k (LSp A) := fun V => (LSp (A - Finsupp.single V.1 1)).comap (LSp A).subtype
  have hq : ∀ V, q V ≠ ⊤ := by
    intro V htop
    apply hlt V.1 V.2
    intro f hf
    have : (⟨f, hf⟩ : LSp A) ∈ q V := htop ▸ Submodule.mem_top
    exact this
  obtain ⟨x, hx⟩ : ∃ x : LSp A, ∀ V : S, x ∉ q V := by
    by_contra hc
    push Not at hc
    obtain ⟨V, hV⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := q)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hc x))
    exact hq V hV
  have hxA : InL A (x : F) := (CPMove_mem _ _).1 x.2
  have hxV : ∀ V ∈ S, ¬ InL (A - Finsupp.single V 1) (x : F) := fun V hV h =>
    hx ⟨V, hV⟩ ((CPMove_mem _ _).2 h)
  have hx0 : (x : F) ≠ 0 := by
    intro h0
    apply hxV V0 hV0
    rw [h0]; intro V t _; simp
  obtain ⟨E, hE⟩ := hDiv (x : F) hx0
  refine ⟨x, E, hx0, hE, ?_⟩
  intro V hV
  have hPV : P ≠ V := fun h => hP (h ▸ hV)
  have hAV : A V = D V := by
    rw [hA, Finsupp.add_apply, Finsupp.single_apply, if_neg hPV, add_zero]
  have hn := hxV V hV
  simp only [InL, not_forall, not_le] at hn
  obtain ⟨V', t, ht, hlt'⟩ := hn
  by_cases hVV : V' = V
  · subst hVV
    have hpos := PadicSections.K.RiemannRochSubspace₂.unif_val_pos V' ht
    have h1 := hxA V' t ht
    rw [hE V' t ht, hAV] at h1
    rw [hE V' t ht, Finsupp.sub_apply, hAV, Finsupp.single_eq_same] at hlt'
    rw [Finsupp.add_apply]
    have a1 : -(D V') ≤ E V' := by
      by_contra hc
      push Not at hc
      exact absurd h1 (not_le.2 (zpow_lt_zpow_right_of_lt_one₀ hpos ht.1 hc))
    have a2 : E V' < -(D V' - 1) := by
      by_contra hc
      push Not at hc
      exact absurd hlt' (not_lt.2 (zpow_le_zpow_right_of_le_one₀ hpos ht.1.le hc))
    omega
  · exfalso
    have h1 := hxA V' t ht
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hVV), sub_zero] at hlt'
    exact absurd h1 (not_le.2 hlt')

end K
end PadicSections
