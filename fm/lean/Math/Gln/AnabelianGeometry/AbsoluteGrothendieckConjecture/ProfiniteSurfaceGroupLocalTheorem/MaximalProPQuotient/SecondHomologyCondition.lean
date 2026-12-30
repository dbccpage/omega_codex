import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.MaximalProPQuotient.FormUnderAutomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.QuotientAction

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up Quo Up_Cut)
open AbsoluteGrothendieck.ClosedSurfaceTowers.Cv (surfSys_of_pre rel_nil_eq_prod_commutators SurfaceRelationSolutions card_surfaceRelationSolutions)
open AbsoluteGrothendieck.CurveSurfaceGroup (as_rel_map)
noncomputable section
open AbsoluteGrothendieck.SecondMomentModules (om)
variable (p : ℕ) [Fact p.Prime]

theorem secondHomologyConditionTransfer_of_surfaceGroup (hT : OpenSubgroupIsSurfaceGroup) (hUp : Up_Cut) : SecondHomologyConditionTransfer p := by
  intro Γ E _ _ _ _ _ _ π g α β U EU Γ1 E1 _ _ _ _ _ _ π1 Q q g1 a b hπ hg hP hU hQ hS
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage hπ))
  have : CompactSpace π1.ker :=
    isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage hQ.2.2.2.1))
  have hq : Up p U q := hQ.2.2.2.2.2.2.2.2.2
  obtain ⟨α1, β1, h1, hI⟩ := hT π.ker g α β U (by omega) hP hU
  have hA := surfSys_of_pre (proP_presentation_maximal_quotient hUp hU hq h1) (two_le_index_mul_genus_sub_one_add_one hU hg)
  have hN : (U.index : ℤ_[p]) ≠ 0 := by
    have : Finite (π.ker ⧸ U) := U.quotient_finite_of_isOpen hU
    exact Nat.cast_ne_zero.2 U.index_ne_zero_of_finite
  have cj : ∀ (e : EU) (u : U), MulAut.conjNormal (e : E) (u : π.ker) ∈ U := fun e u =>
    (hQ.2.1 _).1 (EU.mul_mem (EU.mul_mem e.2 ((hQ.2.1 _).2 u.2)) (EU.inv_mem e.2))
  have key : ∀ (e : EU) (m m' : π.ker → ℤ_[p]), IsHom p ⊤ m → IsHom p ⊤ m' → ∃ l l' : π1.ker → ℤ_[p],
      IsHom p ⊤ l ∧ IsHom p ⊤ l' ∧
      om p (tp fun i => q (α1 i)) (tp fun i => q (β1 i)) l l' = (U.index : ℤ_[p]) * om p (tp α) (tp β) m m' ∧
      om p (tp fun i => q (α1 i)) (tp fun i => q (β1 i)) (fun z => l (MulAut.conjNormal (Q e) z))
        (fun z => l' (MulAut.conjNormal (Q e) z)) = (U.index : ℤ_[p]) * om p (tp α) (tp β)
        (fun z => m (MulAut.conjNormal (e : E) z)) (fun z => m' (MulAut.conjNormal (e : E) z)) := by
    intro e m m' hm hm'
    obtain ⟨l, hl, kl⟩ := exists_isHom_descend_to_proPQuotient hUp hU hq hm
    obtain ⟨l', hl', kl'⟩ := exists_isHom_descend_to_proPQuotient hUp hU hq hm'
    have c : ∀ u : U, MulAut.conjNormal (Q e) (q u) = q ⟨_, cj e u⟩ := fun u =>
      (PuncturedLineGroup.Cv.quotient_map_conjNormal hQ e u ⟨_, cj e u⟩ rfl).symm
    refine ⟨l, l', hl, hl', ?_, ?_⟩
    · rw [← hI p m m' hm hm']
      simp only [om, kl, kl']
    · refine Eq.trans ?_ (hI p _ _ (isHom_comp_continuous_hom (MulAut.conjNormal (e : E) : MulAut π.ker).toMonoidHom (continuous_conjNormal₂ _) hm)
        (isHom_comp_continuous_hom (MulAut.conjNormal (e : E) : MulAut π.ker).toMonoidHom (continuous_conjNormal₂ _) hm'))
      simp only [om, c, kl, kl']
  refine ⟨fun H e1 => ?_, fun hE H e m m' hm hm' => ?_⟩
  · obtain ⟨e, rfl⟩ := hQ.2.2.2.2.2.2.1 e1
    obtain ⟨m, m', hm, hm', h0⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p (surfSys_of_pre (proP_presentation_of_profinite_presentation (p := p) hP) hg)
    obtain ⟨l, l', hl, hl', k1, k2⟩ := key e m m' hm hm'
    rw [hQ.2.2.2.2.2.2.2.1 e]
    refine form_comp_eq_mul_of_other_surface_system hA hS (MulAut.conjNormal (Q e) : MulAut π1.ker).toMonoidHom (continuous_conjNormal₂ _) _
      (form_comp_eq_mul_of_one_pair hA _ _ hl hl' ?_ (k2.trans ?_))
    · refine k1 ▸ mul_ne_zero hN ?_
      exact h0 ▸ one_ne_zero
    · rw [H e m m' hm hm', mul_left_comm, ← k1]
  · let e0 : EU := ⟨e, hE ▸ Subgroup.mem_top e⟩
    obtain ⟨l, l', hl, hl', k1, k2⟩ := key e0 m m' hm hm'
    have k3 := form_comp_eq_mul_of_other_surface_system hS hA (MulAut.conjNormal (Q e0) : MulAut π1.ker).toMonoidHom (continuous_conjNormal₂ _) _ (H (Q e0)) l l' hl hl'
    rw [hQ.2.2.2.2.2.2.2.1 e0] at k3
    refine mul_left_cancel₀ hN (k2.symm.trans (k3.trans ?_))
    rw [mul_left_comm, ← k1]

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂
