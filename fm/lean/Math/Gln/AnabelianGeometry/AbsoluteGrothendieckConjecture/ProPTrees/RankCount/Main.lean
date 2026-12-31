import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.RankChain

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism MulAction Module
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem twisted_additive_apply_conj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {G : Subgroup F} (L La : locallyConstantHomsZMod p F)
    (T : F → ZMod p)
    (hTa : ∀ x ∈ G, ∀ y ∈ G, T (x * y) = T x + T y + (L : F → ZMod p) x * (La : F → ZMod p) y)
    (y z : F) (hy : y ∈ G) (hz : z ∈ G) (hLz : (L : F → ZMod p) z = 0)
    (hLaz : (La : F → ZMod p) z = 0) : T (y⁻¹ * z * y) = T z := by
  have e1 := hTa (y⁻¹ * z) (G.mul_mem (G.inv_mem hy) hz) y hy
  have e2 := hTa y⁻¹ (G.inv_mem hy) z hz
  have e3 := hTa y⁻¹ (G.inv_mem hy) y hy
  rw [inv_mul_cancel, twisted_additive_apply_one p L La T hTa] at e3
  rw [contHomZMod_map_mul, contHomZMod_map_inv, hLz] at e1
  rw [hLaz] at e2
  rw [contHomZMod_map_inv] at e3
  linear_combination e1 + e2 - e3

theorem cnt_main : AbsoluteGrothendieck.ProPTreeDecomposition.CountStatement p := by
  classical
  intro hΔ F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT R r ωs xs hR hc1 hk ε hε0 hε ω
  haveI := finiteDimensional_surfaceHoms p F g a b hS
  have hch := finrank_range_flagValues_chain p hΔ hP hS hT hR hc1 hk ε hε0 hε
  refine ⟨fun ξ hξ => ?_, fun h hh hh0 hTw => ?_⟩
  ·
    set v : Fin k × Bool → ZMod p := fun f => if ωs f = ω then ξ f else 0 with hv
    have hvk : v ∈ LinearMap.ker (vertexRelations p ωs ε) := by
      show vertexRelations p ωs ε v = 0
      funext ω'
      show ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω'), ε f * v f = 0
      rcases eq_or_ne ω' ω with rfl | hne
      · rw [← hξ]
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [hv]
        simp only [(Finset.mem_filter.1 hf).2, if_true]
      · refine Finset.sum_eq_zero fun f hf => ?_
        rw [hv]
        simp only [(Finset.mem_filter.1 hf).2, hne, if_false, mul_zero]
    rw [← range_flagValues_eq_ker_vertexRelations p hΔ hP hS hT hR hc1 hk ε hε0 hε] at hvk
    obtain ⟨hQ, hQv⟩ := hvk
    refine ⟨homZeroExtensionLinear p _ (hQ ω), extendHom_homP p _ _, fun f hf => ?_⟩
    have e : homZeroExtensionLinear p _ (hQ (ωs f)) (flagElement c xs f) = ξ f := by
      have e1 := congrFun hQv f
      rw [hv] at e1
      simp only [hf, if_true] at e1
      exact e1
    rw [hf] at e
    exact e
  ·
    set h' : Fin R → F → ZMod p := fun ω' => if ω' = ω then h else 0 with hh'd
    have hh' : ∀ ω', isLocallyConstantHomZMod p (stabilizer F (r ω')) (h' ω') := by
      intro ω'
      rcases eq_or_ne ω' ω with rfl | hne
      · simpa [hh'd] using hh
      · simp only [hh'd, hne, if_false]
        exact ⟨IsLocallyConstant.const 0, fun _ _ _ _ => by simp⟩
    have hz0 : ∀ f, h' (ωs f) (flagElement c xs f) = 0 := by
      intro f
      rcases eq_or_ne (ωs f) ω with hf | hne
      · simp only [hh'd, hf, if_true]
        exact hh0 f hf
      · simp only [hh'd, hne, if_false, Pi.zero_apply]
    obtain ⟨l, hl, hlr⟩ := exists_hom_extending_vertex_homs p hT (Fin R) r hR.1 hR.2.1 ωs xs hR.2.2 h' hh'
      (fun i => by
        show h' _ (flagElement c xs (i, true)) = h' _ (flagElement c xs (i, false))
        rw [hz0, hz0])
    set L : locallyConstantHomsZMod p F := ⟨l, hl⟩ with hLd
    have hLf : ∀ f, (L : F → ZMod p) (flagElement c xs f) = 0 := fun f =>
      (hlr _ _ (flagGenerator_mem_stabilizer p hT hR f)).trans (hz0 f)
    have hLc : ∀ i, (L : F → ZMod p) (c i) = 0 := fun i => by
      rw [← modPHom_apply_inv_conj p L (xs (i, true)) (c i)]
      exact hLf (i, true)
    have hperp : ∀ l' : locallyConstantHomsZMod p F, evalAtEdgeGenerators p c l' = 0 → homIntersectionForm p a b l' L = 0 := by
      intro l' hl'
      have hl'c : ∀ i, (l' : F → ZMod p) (c i) = 0 := fun i => congrFun hl' i
      have hl'f : ∀ f, (l' : F → ZMod p) (flagElement c xs f) = 0 := fun f => by
        rw [flagElement, modPHom_apply_inv_conj]
        exact hl'c f.1
      obtain ⟨T0, hT0l, hT0a, hT0c⟩ := hTw (l' : F → ZMod p)
        ⟨l'.2.1.comp_continuous continuous_subtype_val, fun x _ y _ => l'.2.2 x y⟩
        (fun f _ => hl'f f)
      have hLω : ∀ ω', ∀ x ∈ stabilizer F (r ω'), (L : F → ZMod p) x = h' ω' x :=
        fun ω' x hx => hlr ω' x hx
      have hT0a' : ∀ x ∈ stabilizer F (r ω), ∀ y ∈ stabilizer F (r ω),
          T0 (x * y) = T0 x + T0 y + (L : F → ZMod p) x * (l' : F → ZMod p) y := by
        intro x hx y hy
        rw [hT0a x hx y hy, hLω ω x hx]
        simp [hh'd]
      have hom : intersectionFormModP p a b (L : F → ZMod p) l' = 0 := by
        refine heisenberg_intersectionFormModP_eq_zero_of_twisted_vertex_maps p hS hT (Fin R) r hR.1 hR.2.1 (ωs (⟨0, hk⟩, true)) L l' hLc hl'c
          (fun ω' => if ω' = ω then T0 else 0) (fun ω' => ?_) (fun ω' x hx y hy => ?_)
          (fun i ω' x hx => ?_)
        · rcases eq_or_ne ω' ω with rfl | hne
          · simpa using hT0l
          · simp only [hne, if_false]
            exact IsLocallyConstant.const 0
        · rcases eq_or_ne ω' ω with rfl | hne
          · simp only [if_true]
            exact hT0a' x hx y hy
          · simp only [hne, if_false]
            rw [hLω _ x hx]
            simp [hh'd, hne]
        · rcases eq_or_ne ω' ω with rfl | hne
          · simp only [if_true]
            have key : ∀ f : Fin k × Bool, f.1 = i → x • r ω' = baseEdgeEndpoint c o t f →
                T0 (x⁻¹ * c i * x) = 0 := by
              intro f hfi hxf
              obtain ⟨hwf, hy⟩ := eq_and_mem_stabilizer_of_smul_eq_flag_end hR f ω' x hxf
              have hzm : flagElement c xs f ∈ stabilizer F (r ω') := by
                rw [hwf]
                exact flagGenerator_mem_stabilizer p hT hR f
              have e1 : x⁻¹ * c i * x = ((xs f)⁻¹ * x)⁻¹ * flagElement c xs f * ((xs f)⁻¹ * x) := by
                subst hfi
                simp only [flagElement]
                group
              rw [e1, twisted_additive_apply_conj p L l' T0 hT0a' _ _ hy hzm (hLf f) (hl'f f)]
              exact hT0c f hwf.symm
            rcases hx with hx | hx
            · exact key (i, true) rfl hx
            · exact key (i, false) rfl hx
          · simp only [hne, if_false, Pi.zero_apply]
      show intersectionFormModP p a b (l' : F → ZMod p) L = 0
      rw [intersectionFormModP_antisymm, hom, neg_zero]
    have hrk : finrank (ZMod p) (LinearMap.range (evalAtEdgeGenerators p c)) ≤
        finrank (ZMod p) (LinearMap.range (finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT))) := by
      have := hch.2.2
      omega
    obtain ⟨bb, hbb⟩ := orthogonal_ker_spanned_of_finrank_le (homIntersectionForm p a b) (eq_zero_of_homIntersectionForm_eq_zero p hS) (edgeClassCrossingHom p hT) (evalAtEdgeGenerators p c)
      (fun l' hl' s => om_edgeClass_eq_zero p hS hT hR s l' (congrFun hl' s)) hrk L hperp
    intro x hx
    have e1 : (L : F → ZMod p) x = h x := by
      show l x = h x
      rw [hlr ω x hx]
      simp [hh'd]
    rw [← e1, hbb]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun s _ => by
      rw [edgeClass_eq_zero_of_smul_eq p hT s (r ω) x (mem_stabilizer_iff.1 hx), mul_zero]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
