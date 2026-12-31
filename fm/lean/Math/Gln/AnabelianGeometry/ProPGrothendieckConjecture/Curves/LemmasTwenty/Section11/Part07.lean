import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open AbsoluteGrothendieck.L0 (Qb)
theorem gm_gen (q a : ℕ) (c₀ : ℝ) (h₀ : c₀ < 1) (f : ℝ → ℝ) (f1 : ∀ c < 1, f c < 1) : ∃ c < (1 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (J : Type)
    (v : J → AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) (r : J → ℝ) (N U : Subgroup Q), p ≠ 2 → (∀ j, IsNonarchimedean (v j) ∧ (∀ c : Qb p, v j (algebraMap _ _ c) = ‖c‖) ∧ 0 < r j) →
    (∀ c > 0, ∀ X, X = KillingClassForms T v D ζ r N N U c → 0 ∈ X ∧ ∀ ξ ∈ X, (∀ μ, (∀ j, v j μ ≤ r j ∧ v j (μ - ξ) < c * r j) → μ ∈ X) ∧ ∀ ξ' ∈ X, ξ - ξ' ∈ X) → p = q →
    (∀ c < 1, ∀ ξ ∈ KillingClassForms T v D ζ r N N U c, ∀ ξ' ∈ KillingClassForms T v D ζ r N N U c, ∃ μ ∈ KillingClassForms T v D ζ r N N U (f c), ∀ j, v j (μ ^ p - ξ ^ (p - 1) * ξ') ≤ (f c * r j) ^ p) →
    (∀ j, v j p ≤ c) ∧ ∀ n (ξ : Fin n → Fin (p ^ a) → T.KK), (∀ i k, ξ i k ∈ KillingClassForms T v D ζ r N N U c₀) →
      ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p ^ a - ∑ i, ∏ k, ξ i k) ≤ (c * r j) ^ p ^ a := by
  have hm : ∀ c < (1 : ℝ), max c (1 / 2) < 1 := fun c h => max_lt h (by norm_num)
  let g : ℝ → ℝ := fun c => max (f (max c (1 / 2))) (max c (1 / 2))
  have g1 : ∀ c < 1, g c < 1 := fun c h => max_lt (f1 _ (hm c h)) (hm c h)
  have g2 : ∀ c, c ≤ g c := fun c => (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨i0, i1⟩ := le_iterate_and_iterate_lt_one g g1 g2 a _ (hm _ h₀)
  generalize hε : g^[a] (max c₀ (1 / 2)) = ε at i0 i1
  have e2 : 1 / 2 ≤ ε := (le_max_right _ _).trans i0
  have e0 : 0 ≤ ε := le_trans (by norm_num) e2
  obtain ⟨c, c1, c2, c3⟩ : ∃ c < (1 : ℝ), ε ≤ c ∧ ε ≤ c ^ q ^ a := by
    have k : (ε ^ (((q ^ a + 1 : ℕ) : ℝ))⁻¹) ^ (q ^ a + 1) = ε := Real.rpow_inv_natCast_pow e0 (Nat.succ_ne_zero _)
    have l : ε ^ (((q ^ a + 1 : ℕ) : ℝ))⁻¹ < 1 := Real.rpow_lt_one e0 i1 (by positivity)
    have m : 0 ≤ ε ^ (((q ^ a + 1 : ℕ) : ℝ))⁻¹ := Real.rpow_nonneg e0 _
    exact ⟨_, l, k.symm.trans_le (pow_le_of_le_one m l.le (Nat.succ_ne_zero _)), k.symm.trans_le (pow_le_pow_of_le_one m l.le (Nat.le_succ _))⟩
  refine ⟨c, c1, ?_⟩
  intro p _ Q _ _ T J v D ζ r N U od h5 xa' hq f2
  subst hq
  have hp : p.Prime := Fact.out
  have r0 j := (h5 j).2.2
  have n j := (h5 j).1
  have vp : ∀ j, v j p ≤ 1 / 2 := fun j => by
    rw [← map_natCast (algebraMap (AbsoluteGrothendieck.L0.Qb p) T.KK), (h5 j).2.1, ← map_natCast (algebraMap ℚ_[p] (AbsoluteGrothendieck.L0.Qb p)), norm_algebraMap', Padic.norm_p, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  have ps : ∀ c : ℝ, max c (1 / 2) > 0 := fun c => lt_max_of_lt_right (by norm_num)
  let X : ℝ → AddSubgroup T.KK := fun c => AddSubgroup.ofSub (KillingClassForms T v D ζ r N N U (max c (1 / 2))) ⟨0, (xa' _ (ps c) _ rfl).1⟩ fun x h y k =>
    sub_eq_add_neg x y ▸ ((xa' _ (ps c) _ rfl).2 x h).2 y k
  have b : ∀ c, ∀ x ∈ X c, ∀ j, v j x ≤ r j := fun c x ⟨_, _, _, _, _, l⟩ j => (l j).1
  refine ⟨fun j => (vp j).trans (e2.trans c2), fun m ξ hξ => ?_⟩
  have A := gm_ind hp v n r X b g g1 g2 (fun d hd x hx y hy => by
    obtain ⟨μ, k, l⟩ := f2 _ (hm d hd) x hx y hy
    refine ⟨μ, gm_mono T v D ζ r0 N N U ((le_max_left _ _).trans (le_max_left _ _)) k, fun j => (l j).trans ?_⟩
    have g0 : 0 ≤ g d := (ps d).le.trans (le_max_right _ _)
    calc _ ≤ (g d * r j) ^ p := (hp.odd_of_ne_two od).strictMono_pow.monotone (mul_le_mul_of_nonneg_right (le_max_left _ _) (r0 j).le)
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one g0 (g1 d hd).le hp.ne_zero) (pow_nonneg (r0 j).le _)) a _ (hm _ h₀) fun j => (vp j).trans (le_max_right _ _)
  rw [hε] at A
  obtain ⟨μ, k, l⟩ : ∑ i, ∏ k, ξ i k ∈ gmP hp v n r (X ε) (b ε) a ε fun j => (vp j).trans e2 :=
    sum_mem fun i _ => A (ξ i) fun k => gm_mono T v D ζ r0 N N U ((le_max_left _ _).trans (le_max_left _ _)) (hξ i k)
  refine ⟨μ, gm_mono T v D ζ r0 N N U (max_le c2 (e2.trans c2)) k, fun j => (l j).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right c3 (pow_nonneg (r0 j).le _)
example (xa : TowerAuxiliaryStatement) (g2 : G2) : RootsOfClassForms := fun q a c₀ h₀ => by
  choose! f f1 f2 using g2 q
  obtain ⟨c, c1, h⟩ := gm_gen q a c₀ h₀ f f1
  exact ⟨c, c1, fun p _ Y T J _ v D ζ r N U s h1 h2 h3 h4 h5 hq => h p Y.Q T J v D ζ r _ _ Y.odd (fun j => ⟨(h5 j).1, (h5 j).2.1, (h5 j).2.2.1⟩)
    (xa p Y T J v D ζ r N U s h1 h2 h3 h4 h5 _ le_rfl) hq fun c k => f2 c k p Y T J v D ζ r N U s h1 h2 h3 h4 h5 hq⟩
end ProPGrothendieck.CurveTowers.T.K
