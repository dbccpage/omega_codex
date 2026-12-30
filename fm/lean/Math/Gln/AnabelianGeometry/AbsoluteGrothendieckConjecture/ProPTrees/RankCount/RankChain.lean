import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.Flags

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism MulAction Module
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V} {R : ℕ} {r : Fin R → V} {ωs : Fin k × Bool → Fin R} {xs : Fin k × Bool → F}

theorem eq_zero_of_homIntersectionForm_eq_zero (hS : SurfSys p ⊤ g a b) (m : locallyConstantHomsZMod p F) (h : ∀ l, homIntersectionForm p a b l m = 0) : m = 0 := by
  have e := hom_eq_zero_of_intersectionFormModP_eq_zero p hS (m : F → ZMod p) m.2 (fun l hl => h ⟨l, hl⟩)
  exact Subtype.ext (funext e)

theorem range_flagValues_le_ker_vertexRelations (ε : Fin k × Bool → ZMod p)
    (hε : ∀ ω h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h →
      ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), ε f * h ((xs f)⁻¹ * c f.1 * xs f) = 0) :
    LinearMap.range (flagValues p c r ωs xs) ≤ LinearMap.ker (vertexRelations p ωs ε) := by
  rintro _ ⟨hP, rfl⟩
  show vertexRelations p ωs ε (flagValues p c r ωs xs hP) = 0
  funext ω
  show ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω),
      ε f * homZeroExtensionLinear p _ (hP (ωs f)) (flagElement c xs f) = 0
  rw [← hε ω _ (extendHom_homP p _ (hP ω))]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [(Finset.mem_filter.1 hf).2]
  rfl

theorem vertexRelations_surjective (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (ε : Fin k × Bool → ZMod p)
    (hε0 : ∀ f, ε f ≠ 0) : Function.Surjective (vertexRelations p ωs ε) := by
  classical
  choose fsel hfsel using exists_flag_at_vertex₃ p hT hR
  intro w
  refine ⟨fun f => if fsel (ωs f) = f then w (ωs f) / ε f else 0, ?_⟩
  funext ω
  show ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω),
      ε f * (if fsel (ωs f) = f then w (ωs f) / ε f else 0) = w ω
  rw [Finset.sum_congr rfl (g := fun f => if fsel ω = f then w ω else 0) fun f hf => by
    rw [(Finset.mem_filter.1 hf).2]
    split_ifs with h
    · subst h
      exact mul_div_cancel₀ _ (hε0 _)
    · exact mul_zero _]
  rw [Finset.sum_ite_eq]
  simp [hfsel]

theorem finrank_range_flagValues_chain (hΔ : AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMapJumps p) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (hc1 : ∀ s, c s ≠ 1) (hk : 0 < k)
    (ε : Fin k × Bool → ZMod p) (hε0 : ∀ f, ε f ≠ 0)
    (hε : ∀ ω h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h →
      ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), ε f * h ((xs f)⁻¹ * c f.1 * xs f) = 0) :
    finrank (ZMod p) (LinearMap.range (flagValues p c r ωs xs)) + R = 2 * k ∧
    finrank (ZMod p) (LinearMap.range (flagJumps p ∘ₗ flagValues p c r ωs xs)) + 1 = k ∧
    finrank (ZMod p) (LinearMap.range (evalAtEdgeGenerators p c)) + R = k + 1 ∧
    finrank (ZMod p) (LinearMap.range (finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT))) + R = k + 1 := by
  classical
  haveI := finiteDimensional_surfaceHoms p F g a b hS
  have hRpos : 0 < R := (ωs (⟨0, hk⟩, true)).pos
  have h1 : finrank (ZMod p) (LinearMap.range (flagValues p c r ωs xs)) + R ≤ 2 * k := by
    have := finrank_add_le_of_le_ker_of_surjective (vertexRelations p ωs ε) (vertexRelations_surjective p hT hR ε hε0) _ (range_flagValues_le_ker_vertexRelations p ε hε)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at this
    omega
  have h2 : k ≤ finrank (ZMod p) (LinearMap.range (flagJumps p ∘ₗ flagValues p c r ωs xs)) + 1 := by
    obtain ⟨u, -, hu⟩ := hΔ F g a b k c V o t hP hS hT R r ωs xs hR hc1 1 le_rfl
    refine le_finrank_add_one_of_ker_le (∑ s, ((u s).val : ZMod p) • LinearMap.proj s) _ ?_
    intro θ hθ
    have hθ' : ∑ s, ((u s).val : ZMod p) * θ s = 0 := by
      have := LinearMap.mem_ker.1 hθ
      simpa [LinearMap.sum_apply] using this
    obtain ⟨h, hh, hj⟩ := hu θ hθ'
    refine ⟨fun ω => homOfHomOnSubgroup p _ (h ω) (hh ω), ?_⟩
    funext s
    show homZeroExtensionLinear p _ (homOfHomOnSubgroup p _ (h (ωs (s, true))) (hh _)) (flagElement c xs (s, true)) -
      homZeroExtensionLinear p _ (homOfHomOnSubgroup p _ (h (ωs (s, false))) (hh _)) (flagElement c xs (s, false)) = θ s
    rw [extendHom_apply_of_mem p _ _ _ (flagGenerator_mem_stabilizer p hT hR _), extendHom_apply_of_mem p _ _ _ (flagGenerator_mem_stabilizer p hT hR _)]
    exact hj s
  have h3 : k + 1 ≤ finrank (ZMod p) (LinearMap.range (finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT))) + R :=
    succ_le_finrank_range_add_of_ker_le_range _ (quotientGraphCoboundary p ωs) hRpos (by funext s; simp [quotientGraphCoboundary]) (ker_finLinearCombination_crossing_le_coboundaries p hT hR)
  have h4 := finrank_range_finLinearCombination_le_of_nondegenerate (homIntersectionForm p a b) (eq_zero_of_homIntersectionForm_eq_zero p hS) (edgeClassCrossingHom p hT)
  have h5 : finrank (ZMod p) (LinearMap.range (LinearMap.pi fun s => (homIntersectionForm p a b).flip (edgeClassCrossingHom p hT s)))
      ≤ finrank (ZMod p) (LinearMap.range (evalAtEdgeGenerators p c)) := by
    have hle : LinearMap.ker (evalAtEdgeGenerators p c) ≤
        LinearMap.ker (LinearMap.pi fun s => (homIntersectionForm p a b).flip (edgeClassCrossingHom p hT s)) := by
      intro l hl
      have hl' : evalAtEdgeGenerators p c l = 0 := hl
      show (LinearMap.pi fun s => (homIntersectionForm p a b).flip (edgeClassCrossingHom p hT s)) l = 0
      funext s
      show homIntersectionForm p a b l (edgeClassCrossingHom p hT s) = 0
      exact om_edgeClass_eq_zero p hS hT hR s l (congrFun hl' s)
    have e1 := LinearMap.finrank_range_add_finrank_ker (evalAtEdgeGenerators p c)
    have e2 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.pi fun s => (homIntersectionForm p a b).flip (edgeClassCrossingHom p hT s))
    have e3 := Submodule.finrank_mono hle
    omega
  have h6 := finrank_range_comp_add_le_of_comp_eq_zero (flagValues p c r ωs xs) (flagJumps p) (restrictToVertexGroups p r) (fun l => D_rho_res p hT hR l)
  have h7 : finrank (ZMod p) (LinearMap.range (flagValues p c r ωs xs ∘ₗ restrictToVertexGroups p r)) =
      finrank (ZMod p) (LinearMap.range (evalAtEdgeGenerators p c)) := by
    rw [flagValues_comp_restrictToVertexGroups p hT hR, LinearMap.range_comp]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (flagDuplicate_inj p) _)).symm
  omega

theorem range_flagValues_eq_ker_vertexRelations (hΔ : AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMapJumps p) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (hc1 : ∀ s, c s ≠ 1) (hk : 0 < k)
    (ε : Fin k × Bool → ZMod p) (hε0 : ∀ f, ε f ≠ 0)
    (hε : ∀ ω h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h →
      ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), ε f * h ((xs f)⁻¹ * c f.1 * xs f) = 0) :
    LinearMap.range (flagValues p c r ωs xs) = LinearMap.ker (vertexRelations p ωs ε) := by
  have h1 := (finrank_range_flagValues_chain p hΔ hP hS hT hR hc1 hk ε hε0 hε).1
  have e1 := LinearMap.finrank_range_add_finrank_ker (vertexRelations p ωs ε)
  rw [LinearMap.range_eq_top.2 (vertexRelations_surjective p hT hR ε hε0), finrank_top] at e1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at e1
  exact Submodule.eq_of_le_of_finrank_le (range_flagValues_le_ker_vertexRelations p ε hε) (by omega)
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
