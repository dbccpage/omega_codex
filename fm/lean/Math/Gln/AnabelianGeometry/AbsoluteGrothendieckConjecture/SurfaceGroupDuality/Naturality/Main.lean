import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.CupCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.Zero

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cupProductMulDegree_of_sections (hS : Sec_Cut p) (hL : LinkStatement p) (hA : Alg_Cut) (hD : Dense_Cut p) : CupProductMulDegree p := by
  intro V _ _ _ _ _ _ g n g' n' s s' d π k t hP hs hO R _ _ _ hR ψ hψ φ φ' m m' hφ hφ' hJ hm'
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hn' : n' = 0 := by
      by_contra h
      exact (π ⟨0, Nat.pos_of_ne_zero h⟩).elim0
    subst hn'
    have hJ' : UnderlyingCochain (ψ ∘ s') (relativeCochain s' φ' m') = φ' ∘ s' := by
      rw [Jc_eq_self_of_closed_surface]
      funext j
      rcases j with i | i | c
      · rfl
      · rfl
      · exact c.elim0
    refine ⟨hJ', ?_⟩
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      have htriv : ∀ v : V, v = 1 := by
        intro v
        have hv : v ∈ closure ((Subgroup.closure (Set.range s) : Subgroup V) : Set V) := by
          rw [(hD V 0 0 s hP hs).closure_eq]
          trivial
        rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.coe_bot, closure_singleton] at hv
        exact hv
      have hφs : φ ∘ s = 0 := funext fun j => by
        rw [Function.comp_apply, htriv (s j)]
        exact crossedHom_map_one_eq_zero ψ φ hφ.2
      have hφs' : φ ∘ s' = 0 := funext fun j => by
        rw [Function.comp_apply, htriv (s' j)]
        exact crossedHom_map_one_eq_zero ψ φ hφ.2
      rw [(hA R g' 0 (ψ ∘ s') (as_rel_psi ψ s' hO.1)).2.2.2.1, (hA R 0 0 (ψ ∘ s) (as_rel_psi ψ s hs.1)).2.2.2.1,
        hφs, hφs', zero_dotProduct, zero_dotProduct, smul_zero]
    · rw [cup_relativeCochain_eq_neg_ev_z ψ φ φ' s' m' hJ', cup_relativeCochain_eq_neg_ev_z ψ φ φ' s m hJ, smul_neg, neg_inj]
      exact na_zero hA hL hS hg s s' d hP hs hO.1 (hO.2.2.2 rfl) hR ψ hψ φ φ' hφ hφ'
  · obtain ⟨z, hzc, hz⟩ := exists_continuous_cup_primitive s hP hs hn hS hR ψ hψ φ φ' hφ hφ'
    exact cup_relativeCochain_eq_degree_smul s s' d π k t hs.1 hO hR ψ hψ φ φ' m m' hφ hφ' hJ hm' z hzc hz
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
