import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.VertexSides

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {n k : ℕ} {x : Fin n → F} {c : Fin k → F} {i i' : F →* D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  [MulAction D V] [ContinuousSMul D V] {o t : procyclicCosetSpace (Fam i i' x c) → V}
  {R : ℕ} {rr : Fin R → V} {ωs : Fin (n + (k + k)) × Bool → Fin R} {xs : Fin (n + (k + k)) × Bool → D}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [CompactSpace D] [TotallyDisconnectedSpace D]
  [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem mirror_side_iff_not_side (hside : ∀ v : V, stabilizerInConjImage i v ∨ stabilizerInConjImage i' v) (hdl : pre_Dlt x i i')
    (hT : isProfiniteTreeModP p (Fam i i' x c) V o t) (hR : isReducedTree (Fam i i' x c) V o t)
    (hm : ∀ s, MaxCyc (Fam i i' x c s)) (τ : D ≃* D) (hinv : ∀ d, τ (τ d) = d)
    (hτi : ∀ u, τ (i u) = i' u) (hτi' : ∀ u, τ (i' u) = i u) (σ : V → V) (hss : ∀ v, σ (σ v) = v)
    (hst : ∀ (v : V) (d : D), d ∈ stabilizer D v ↔ τ d ∈ stabilizer D (σ v)) (σb : Fin R → Fin R)
    (h : Fin R → D) (hh : ∀ ω, h ω • rr (σb ω) = σ (rr ω)) (ω : Fin R) :
    stabilizerInConjImage i (rr (σb ω)) ↔ ¬ stabilizerInConjImage i (rr ω) := by
  rw [← stabilizerInConjImage_smul_iff (h ω), hh]
  constructor
  · intro h1 h2
    have h3 := stabilizerInConjImage_involution τ hinv hτi σ hst h1
    rw [hss] at h3
    exact not_stabilizerInConjImage_both p hdl hT hR hm _ ⟨h2, h3⟩
  · intro h2
    exact stabilizerInConjImage_involution τ hinv hτi' σ hst ((hside _).resolve_left h2)

variable (hRe : ∀ f, xs f • rr (ωs f) = baseEdgeEndpoint (Fam i i' x c) o t f)
  (hside : ∀ v : V, stabilizerInConjImage i v ∨ stabilizerInConjImage i' v)
  (hST : FixesTwoVerticesFixesEdge p) (hP : ProP p D) (hT : isProfiniteTreeModP p (Fam i i' x c) V o t)
  (hm : ∀ s, MaxCyc (Fam i i' x c s))
  (hnc : ∀ s s', s ≠ s' → ¬ ConjCyc (Fam i i' x c s) (Fam i i' x c s'))
  (hmal : ∀ (s : Fin (n + (k + k))) (u : D), u ∉ Cyc (Fam i i' x c s) →
    Cyc (Fam i i' x c s) ⊓ Cyc (u * Fam i i' x c s * u⁻¹) = ⊥)
  (τ : D ≃* D) (hτ : Continuous τ) (hinv : ∀ d, τ (τ d) = d) (σ : V → V) (hss : ∀ v, σ (σ v) = v)
  (hsg : ∀ (g : D) (v : V), σ (g • v) = τ g • σ v)
  (hst : ∀ (v : V) (d : D), d ∈ stabilizer D v ↔ τ d ∈ stabilizer D (σ v))
  (hτi : ∀ u, τ (i u) = i' u) (σb : Fin R → Fin R) (h : Fin R → D) (r0 : D →* F)
  (hrτ : ∀ d, r0 (τ d) = r0 d)
  (hfold : ∀ (ω ω' : Fin R) (x y : D), σ (x • rr ω) = y • rr ω' →
    σb ω = ω' ∧ y⁻¹ * τ x * h ω ∈ stabilizer D (rr ω'))
include hRe hST hP hT hm hnc hmal hτ hinv hss hsg hst hτi hrτ hfold

omit [TotallyDisconnectedSpace F] in
theorem edge_flags_fold (j : Fin k) : ∃ sw : Bool, ∀ s : Bool,
    σb (ωs (Fin.natAdd n (Fin.natAdd k j), s)) = ωs (Fin.natAdd n (Fin.castAdd k j), xor sw s) ∧
    (r0 (xs (Fin.natAdd n (Fin.castAdd k j), xor sw s)))⁻¹ * r0 (xs (Fin.natAdd n (Fin.natAdd k j), s)) *
      r0 (h (ωs (Fin.natAdd n (Fin.natAdd k j), s))) ∈
        (stabilizer D (rr (ωs (Fin.natAdd n (Fin.castAdd k j), xor sw s)))).map r0 := by
  have hf := fun (f f'' : Fin (n + (k + k)) × Bool) =>
    pre_fold τ σ σb h r0 hrτ hRe hfold f f'' 1 (map_one r0)
  rcases mirror_node_edge_ends p hST hP hT hm hnc hmal τ hτ hinv σ hss hsg hst (cc := c j) hτi
    (pre_fam_i i i' x c j) (pre_fam_i' i i' x c j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨false, fun s => hf _ _ ?_⟩
    cases s
    · show σ (o _) = 1 • o _
      rw [one_smul]; exact h1
    · show σ (t _) = 1 • t _
      rw [one_smul]; exact h2
  · refine ⟨true, fun s => hf _ _ ?_⟩
    cases s
    · show σ (o _) = 1 • t _
      rw [one_smul]; exact h1
    · show σ (t _) = 1 • o _
      rw [one_smul]; exact h2

omit [TotallyDisconnectedSpace F] in
include hside in
theorem cusp_flag_fold (hR : isReducedTree (Fam i i' x c) V o t) (hdl : pre_Dlt x i i') (hτi' : ∀ u, τ (i' u) = i u)
    (tt : Fin n → D) (htt : ∀ b, τ (tt b) = (tt b)⁻¹) (hrel : ∀ b, i (x b) = tt b * i' (x b) * (tt b)⁻¹)
    (hrt : ∀ b, r0 (tt b) = 1) (b : Fin n) (s : Bool) :
    σb (ωs (Fin.castAdd (k + k) b, s)) = ωs (Fin.castAdd (k + k) b, !s) ∧
    (r0 (xs (Fin.castAdd (k + k) b, !s)))⁻¹ * r0 (xs (Fin.castAdd (k + k) b, s)) *
      r0 (h (ωs (Fin.castAdd (k + k) b, s))) ∈ (stabilizer D (rr (ωs (Fin.castAdd (k + k) b, !s)))).map r0 := by
  obtain ⟨-, h1, h2⟩ := cusp_edge_exactly_one_end_on_side p hRe hside hST hP hT hm hnc hmal τ hτ hinv σ hss hsg hst hR hdl hτi hτi'
    tt htt hrel b
  refine pre_fold τ σ σb h r0 hrτ hRe hfold _ _ (tt b)⁻¹ (by rw [map_inv, hrt, inv_one]) ?_
  cases s
  · exact h1
  · exact h2
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
