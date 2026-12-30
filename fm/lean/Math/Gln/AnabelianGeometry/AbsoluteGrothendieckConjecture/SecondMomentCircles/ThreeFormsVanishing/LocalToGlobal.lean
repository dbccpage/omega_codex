import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.LocalStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeLinearMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem lt_g_PhiPow_thm : lt_PhiPow p := by
  intro ι _ Φ hΦ k x i
  exact AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.orb_pow_cong p Φ hΦ k x i

theorem lt_g_cell_clopen {ι : Type} [Fintype ι] (n : ℕ) (a : Lat p ι) :
    IsClopen (cell p n a) := by
  have hr : ((p : ℝ) ^ (-(n : ℤ))) ≠ 0 := (zpow_pos (by exact_mod_cast hp.out.pos) _).ne'
  have : cell p n a = ⋂ i, (fun y : Lat p ι => y i) ⁻¹'
      Metric.closedBall (a i) ((p : ℝ) ^ (-(n : ℤ))) := by
    ext y
    simp [cell, dist_eq_norm]
  rw [this]
  apply isClopen_iInter_of_finite
  intro i
  exact (IsUltrametricDist.isClopen_closedBall (x := a i) hr).preimage (continuous_apply i)

theorem lt_g_lam_close {ι : Type} [Fintype ι] (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ)
    (x a : Lat p ι) (h : ∀ i, ‖a i - x i‖ ≤ InvPrimePow₂ p n) : ‖l a - l x‖ ≤ InvPrimePow₂ p n := by
  have hd : ∀ i, ∃ c : ℤ_[p], a i - x i = (p : ℤ_[p]) ^ n * c := fun i =>
    Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (h i))
  choose w hw using hd
  have hax : a - x = ((p : ℤ_[p]) ^ n) • w := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw i]
  rw [← map_sub, hax, map_smul, smul_eq_mul, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (zpow_pos (by exact_mod_cast hp.out.pos) _).le
    (PadicInt.norm_le_one _)

theorem lt_g_L3_of (hloc : localThreeFormsVanishing p) (hLOC : LocalProperty p) (hcellVanishing : VanishingOfCellVanishing p) : VanishingOfOrderTwoGrowth p := by
  intro ι _ μ B Φ lam u hΦ hlam hu hinj hO hF hR hI hSc f hf
  have hS : IsClopen {x | f x ≠ 0} := (f.isLocallyConstant.isClopen_fiber 0).compl
  refine hLOC (Lat p ι) μ {x | f x ≠ 0} hS ?_ f (fun y hy => by simpa using hy)
  intro x hx
  have hne : ∀ j, lam j x ≠ 0 := fun j h0 => hx (hf x ⟨j, h0⟩)
  set V := ∑ j, (lam j x).valuation with hV
  have hxV : ∀ j, InvPrimePow₂ p V ≤ ‖lam j x‖ := by
    intro j
    rw [PadicInt.norm_eq_zpow_neg_valuation (hne j)]
    have hjV : (lam j x).valuation ≤ V := by
      rw [hV]
      exact Finset.single_le_sum (f := fun j => (lam j x).valuation)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact LatticeOrbitSums.invPrimePow_le_of_exponent_le p hjV
  have hlt : InvPrimePow₂ p (V + 2) < InvPrimePow₂ p V :=
    zpow_lt_zpow_right₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  have hxx : x ∈ cell p (V + 2) x := by
    simp only [cell, Set.mem_ofPred_eq, sub_self, norm_zero]
    intro i
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).le
  refine ⟨cell p (V + 2) x, lt_g_cell_clopen p _ _, hxx, ?_⟩
  refine hcellVanishing ι μ _ (lt_g_cell_clopen p _ _) ⟨V + 2, ?_⟩
  intro n hn a ha g hg
  refine hloc ι μ B Φ lam u hΦ hlam hu hinj hO hF hR hI hSc a V n ?_ hn g hg
  intro j
  have hd : ‖lam j a - lam j x‖ ≤ InvPrimePow₂ p (V + 2) := lt_g_lam_close p (lam j) (V + 2) x a ha
  have h1 : ‖lam j x‖ ≤ max ‖lam j a - lam j x‖ ‖lam j a‖ := by
    have := IsUltrametricDist.norm_add_le_max (lam j x - lam j a) (lam j a)
    rwa [sub_add_cancel, norm_sub_rev] at this
  rcases le_max_iff.1 h1 with h | h
  · exact absurd (lt_of_le_of_lt (h.trans hd) hlt) (not_lt.2 (hxV j))
  · exact (hxV j).trans h

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
