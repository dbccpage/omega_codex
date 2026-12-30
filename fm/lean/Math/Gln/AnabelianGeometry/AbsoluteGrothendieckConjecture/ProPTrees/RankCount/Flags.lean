import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.LinearMaps

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism MulAction Module
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V} {R : ℕ} {r : Fin R → V} {ωs : Fin k × Bool → Fin R} {xs : Fin k × Bool → F}

theorem flagGenerator_mem_stabilizer (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (f : Fin k × Bool) :
    flagElement c xs f ∈ stabilizer F (r (ωs f)) := by
  have hc : c f.1 ∈ Cyc (c f.1) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  show ((xs f)⁻¹ * c f.1 * xs f) • r (ωs f) = r (ωs f)
  rw [mul_smul, mul_smul, hR.2.2 f, smul_edge_endpoint_eq_of_mem_cyc p c o t hT f.1 f.2 _ hc, ← hR.2.2 f, inv_smul_smul]

theorem eq_and_mem_stabilizer_of_smul_eq_flag_end (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (f : Fin k × Bool) (ω : Fin R) (x : F)
    (hx : x • r ω = baseEdgeEndpoint c o t f) : ω = ωs f ∧ (xs f)⁻¹ * x ∈ stabilizer F (r ω) := by
  have h1 : ω = ωs f := hR.2.1 ω _ ((xs f)⁻¹ * x) (by rw [mul_smul, hx, ← hR.2.2 f, inv_smul_smul])
  refine ⟨h1, ?_⟩
  show ((xs f)⁻¹ * x) • r ω = r ω
  have h2 := hR.2.2 f
  subst h1
  rw [mul_smul, hx, ← h2, inv_smul_smul]

theorem exists_flag_at_vertex₃ (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (ω : Fin R) :
    ∃ f, ωs f = ω := by
  obtain ⟨-, -, heo, het, hcov, -⟩ := hT
  have hv : ∀ (e : procyclicCosetSpace c) (b : Bool), cond b (t e) (o e) = r ω → ∃ f, ωs f = ω := by
    intro e b he
    refine ⟨(e.1, b), ?_⟩
    have he' := edge_eq_out_smul_baseEdge c e
    have h2 : (Quotient.out e.2 * xs (e.1, b)) • r (ωs (e.1, b)) = r ω := by
      rw [mul_smul, hR.2.2 (e.1, b), ← he]
      cases b
      · show Quotient.out e.2 • o (baseEdge c e.1) = o e
        rw [← heo, ← he']
      · show Quotient.out e.2 • t (baseEdge c e.1) = t e
        rw [← het, ← he']
    exact hR.2.1 _ _ _ h2
  rcases hcov (r ω) with ⟨e, he⟩ | ⟨e, he⟩
  · exact hv e false he
  · exact hv e true he

theorem flagValues_comp_restrictToVertexGroups (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) :
    flagValues p c r ωs xs ∘ₗ restrictToVertexGroups p r = flagDuplicate p ∘ₗ evalAtEdgeGenerators p c := by
  ext l f
  show homZeroExtensionLinear p _ (restrictToVertexGroups p r l (ωs f)) (flagElement c xs f) = (l : F → ZMod p) (c f.1)
  rw [extendHom_apply_of_mem p _ _ _ (flagGenerator_mem_stabilizer p hT hR f), restrictToVertexGroups_apply]
  exact modPHom_apply_inv_conj p l _ _

theorem D_rho_res (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (l : locallyConstantHomsZMod p F) :
    flagJumps p (flagValues p c r ωs xs (restrictToVertexGroups p r l)) = 0 := by
  have e := LinearMap.congr_fun (flagValues_comp_restrictToVertexGroups p hT hR) l
  simp only [LinearMap.comp_apply] at e
  rw [e]
  funext s
  show (l : F → ZMod p) (c s) - (l : F → ZMod p) (c s) = 0
  exact sub_self _

def edgeClassPrimitive (hT : isProfiniteTreeModP p c V o t) (s : Fin k) : locallyConstantModP p V :=
  Classical.choose (hT.2.2.2.2.2.2 (edgeOrbitIndicator p c s))

theorem edgeClassPrimitive_jump (hT : isProfiniteTreeModP p c V o t) (s : Fin k) (e : procyclicCosetSpace c) :
    edgeClassPrimitive p hT s (t e) - edgeClassPrimitive p hT s (o e) = edgeOrbitIndicator p c s e :=
  Classical.choose_spec (hT.2.2.2.2.2.2 (edgeOrbitIndicator p c s)) e

def edgeClassCrossingHom (hT : isProfiniteTreeModP p c V o t) (s : Fin k) : locallyConstantHomsZMod p F :=
  ⟨fun z => edgeClassPrimitive p hT s (z • o (baseEdge c s)) - edgeClassPrimitive p hT s (o (baseEdge c s)),
    (crossingHom_mem_H0 p hT s _ (edgeClassPrimitive_jump p hT s) _).1⟩

theorem edgeClass_eq_zero_of_smul_eq (hT : isProfiniteTreeModP p c V o t) (s : Fin k) (w : V) (y : F) (hy : y • w = w) :
    (edgeClassCrossingHom p hT s : F → ZMod p) y = 0 :=
  (crossingHom_mem_H0 p hT s _ (edgeClassPrimitive_jump p hT s) _).2 w y hy

theorem om_edgeClass_eq_zero (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t)
    (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) (s : Fin k) (l : locallyConstantHomsZMod p F) (hl : (l : F → ZMod p) (c s) = 0) :
    homIntersectionForm p a b l (edgeClassCrossingHom p hT s) = 0 :=
  intersectionFormModP_crossing_eq_zero_of_glue p hS hT (Fin R) r hR.1 hR.2.1 s _ (edgeClassPrimitive_jump p hT s) l l.2 (fun _ _ => 0)
    (fun _ => ⟨IsLocallyConstant.const 0, fun _ _ _ _ => by simp⟩)
    (fun i ω ω' x x' _ _ => by rw [hl]; simp) (o (baseEdge c s))

theorem ker_finLinearCombination_crossing_le_coboundaries (hT : isProfiniteTreeModP p c V o t) (hR : AbsoluteGrothendieck.ProPTreeDecomposition.Reps c o t r ωs xs) :
    LinearMap.ker (finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT)) ≤ LinearMap.range (quotientGraphCoboundary p ωs) := by
  intro a ha
  have ha' : finLinearCombination (K := ZMod p) (edgeClassCrossingHom p hT) a = 0 := ha
  obtain ⟨φ, hφ⟩ := partB_fwd p hT (fun s => edgeClassPrimitive p hT s) (fun s e => edgeClassPrimitive_jump p hT s e) r
    (fun s => ωs (s, false)) (fun s => ωs (s, true)) (fun s => ⟨xs (s, false), hR.2.2 (s, false)⟩)
    (fun s => ⟨xs (s, true), hR.2.2 (s, true)⟩) a (fun z => by
      have e := congrArg (fun m : locallyConstantHomsZMod p F => (m : F → ZMod p) z) ha'
      simp only [finLinearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at e
      exact e)
  exact ⟨φ, funext fun s => (hφ s).symm⟩
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
