import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism MulAction Module
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rank_of (hFD : AbsoluteGrothendieck.ProPTreeDecomposition.FD_Cut p) : AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupRankSum p := by
  classical
  intro hΔ F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT R r ωs xs hR hc1 hk ε hε0 hε
  haveI := finiteDimensional_surfaceHoms p F g a b hS
  haveI : ∀ ω, FiniteDimensional (ZMod p) (locallyConstantHomsZMod p (stabilizer F (r ω))) :=
    fun ω => hFD F g a b k c V o t hP hS hT (r ω)
  have hch := finrank_range_flagValues_chain p hΔ hP hS hT hR hc1 hk ε hε0 hε
  have hker : LinearMap.ker (flagJumps p ∘ₗ flagValues p c r ωs xs) = LinearMap.range (restrictToVertexGroups p r) := by
    refine le_antisymm (fun hQ hQ0 => ?_) ?_
    · have hQ0' : flagJumps p (flagValues p c r ωs xs hQ) = 0 := hQ0
      obtain ⟨l, hl, hlr⟩ := exists_hom_extending_vertex_homs p hT (Fin R) r hR.1 hR.2.1 ωs xs hR.2.2
        (fun ω => homZeroExtensionLinear p _ (hQ ω)) (fun ω => extendHom_homP p _ _) (fun i => by
          have e := congrFun hQ0' i
          exact sub_eq_zero.1 e)
      refine ⟨⟨l, hl⟩, ?_⟩
      funext ω
      refine Subtype.ext (funext fun x => ?_)
      show l x = _
      rw [hlr ω x x.2, extendHom_apply_of_mem p _ _ _ x.2]
    · rintro _ ⟨l, rfl⟩
      exact D_rho_res p hT hR l
  have hker2 : LinearMap.ker (restrictToVertexGroups p r) = LinearMap.range (finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT)) := by
    refine le_antisymm (fun m hm => ?_) ?_
    · have hm0 : ∀ ω, ∀ y ∈ stabilizer F (r ω), (m : F → ZMod p) y = 0 := by
        intro ω y hy
        have e := congrArg (fun Q : (∀ ω, locallyConstantHomsZMod p (stabilizer F (r ω))) =>
          ((Q ω : locallyConstantHomsZMod p (stabilizer F (r ω))) : stabilizer F (r ω) → ZMod p) ⟨y, hy⟩)
          (show restrictToVertexGroups p r m = 0 from hm)
        exact e
      have hmc : ∀ i, (m : F → ZMod p) (c i) = 0 := fun i => by
        rw [← modPHom_apply_inv_conj p m (xs (i, true)) (c i)]
        exact hm0 _ _ (flagGenerator_mem_stabilizer p hT hR (i, true))
      have hperp : ∀ l' : locallyConstantHomsZMod p F, evalAtEdgeGenerators p c l' = 0 → homIntersectionForm p a b l' m = 0 := by
        intro l' hl'
        exact heisenberg_intersectionFormModP_eq_zero_of_twisted_vertex_maps p hS hT (Fin R) r hR.1 hR.2.1 (ωs (⟨0, hk⟩, true)) l' m
          (fun i => congrFun hl' i) hmc (fun _ => 0) (fun _ => IsLocallyConstant.const 0)
          (fun ω x _ y hy => by simp [hm0 ω y hy]) (fun _ _ _ _ => rfl)
      have hrk : finrank (ZMod p) (LinearMap.range (evalAtEdgeGenerators p c)) ≤
          finrank (ZMod p) (LinearMap.range (finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT))) := by
        have := hch.2.2
        omega
      obtain ⟨bb, hbb⟩ := orthogonal_ker_spanned_of_finrank_le (homIntersectionForm p a b) (eq_zero_of_homIntersectionForm_eq_zero p hS) (edgeClassCrossingHom p hT) (evalAtEdgeGenerators p c)
        (fun l' hl' s => om_edgeClass_eq_zero p hS hT hR s l' (congrFun hl' s)) hrk m hperp
      exact ⟨bb, hbb.symm⟩
    · rintro _ ⟨bv, rfl⟩
      show restrictToVertexGroups p r (finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT) bv) = 0
      funext ω
      refine Subtype.ext (funext fun x => ?_)
      show ((finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT) bv : locallyConstantHomsZMod p F) : F → ZMod p) x = 0
      simp only [finLinearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_eq_zero fun s _ => by
        rw [edgeClass_eq_zero_of_smul_eq p hT s (r ω) x x.2, mul_zero]
  have e1 := LinearMap.finrank_range_add_finrank_ker (flagJumps p ∘ₗ flagValues p c r ωs xs)
  rw [Module.finrank_pi_fintype, hker] at e1
  have e2 := LinearMap.finrank_range_add_finrank_ker (restrictToVertexGroups (F := F) p r)
  rw [X_rank p a b hS, hker2] at e2
  omega
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
