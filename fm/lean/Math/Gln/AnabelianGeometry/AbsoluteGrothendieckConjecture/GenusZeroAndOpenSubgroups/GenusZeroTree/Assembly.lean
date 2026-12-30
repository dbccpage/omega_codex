import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroTree.Homomorphisms

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem genusZeroTreeStatement_of_flows_of_crossing (hFl : quotientFlowsEqHomValues p) (hRg : crossingZeroOfVertexHomDifference p) : GenusZeroTreeStatement p := by
  intro hGraph hUnit F _ _ _ _ _ _ g n α β x hP hM D _ _ _ _ _ _ G A B i i' r tt c0 hD hg hGn k c ι
    hK hcus
  subst hg
  obtain ⟨V, iT, iC, i2, iTD, iA, iS, o, t, hT, hR, hU⟩ := hUnit D G A B k c hK
  classical
  have hfin : Finite (MulAction.orbitRel.Quotient D V) := finite_vertex_orbits_of_tree p c o t hT
  letI : Fintype (MulAction.orbitRel.Quotient D V) := Fintype.ofFinite _
  obtain ⟨-, -, -, -, hcr, hri, -⟩ := hD
  have hout : ∀ w : V, ∃ x : D, x • (vertexOrbitClass D w).out = w := by
    intro w
    obtain ⟨x, hx⟩ := exists_smul_eq_orbitClass_out D w
    exact ⟨x⁻¹, by rw [← hx, inv_smul_smul]⟩
  obtain ⟨u, hu0, hflow⟩ := hFl D G A B k c hK V o t hT hU (MulAction.orbitRel.Quotient D V)
    (fun ω => ω.out) (fun w => ⟨vertexOrbitClass D w, hout w⟩)
    (fun ω ω' x hx => by
      have e : ∀ ω : MulAction.orbitRel.Quotient D V, vertexOrbitClass D ω.out = ω :=
        fun ω => Quotient.out_eq ω
      rw [← e ω, ← e ω', ← hx, orbitClass_smul])
    (edgeEndOrbit o) (edgeEndOrbit t) (fun s => hout _) (fun s => hout _)
  have hsum : ∀ l ∈ locallyConstantHomsZMod p D, ∑ b, l (i (x b)) = 0 := fun l hl =>
    markSys_sum_cusps_eq_zero p α β x hM (fun z => l (i z)) (fun a b => by
      show l (i (a * b)) = l (i a) + l (i b)
      rw [map_mul, hl.2])
  have hex : ∀ a : Fin n → ZMod p, ∑ b, a b = 0 →
      ∃ l ∈ locallyConstantHomsZMod p D, ∀ b, l (i (x b)) = a b := by
    intro a ha
    obtain ⟨m, hmlc, hmadd, hmx⟩ := exists_hom_cusp_values_of_sum_eq_zero p α β x hM a ha
    refine ⟨fun d => m (r d), ⟨hmlc.comp_continuous hcr, fun y z => ?_⟩, fun b => ?_⟩
    · show m (r (y * z)) = m (r y) + m (r z)
      rw [map_mul, hmadd]
    · show m (r (i (x b))) = a b
      rw [hri, hmx]
  have hfl : ∀ l ∈ locallyConstantHomsZMod p D, Flow p (edgeEndOrbit o) (edgeEndOrbit t) (fun s => u s * l (c s)) :=
    fun l hl => (hflow _).2 ⟨l, hl, fun _ => rfl⟩
  have hH0c := hom_vanishes_on_vertex_groups_of_classes p hK hT hGn c0 ι (fun a ha => by
    obtain ⟨l, hl, hla⟩ := hex a ha
    exact ⟨l, hl, fun b => by rw [hcus, hla]⟩) u hu0 hfl
  have hH0 : ∀ χ ∈ locallyConstantHomsZMod p D, (∀ s, χ (c s) = 0) → ∀ (v : V) (y : D), y • v = v → χ y = 0 :=
    fun χ hχ h => hH0c χ hχ (fun b => h _)
  have hthree : ∀ q0 : Fin k × Bool, (∃ l ∈ locallyConstantHomsZMod p D, l (c q0.1) ≠ 0) →
      3 ≤ val (edgeEndOrbit o) (edgeEndOrbit t) (vertexOrbitClass D (baseEdgeEndpoint c o t q0)) :=
    fun q0 hl => three_le_valence_quotient_graph p hRg hK hT hR hH0 q0 (hU q0.1 hl)
  obtain ⟨g1, g2, g3⟩ := hGraph (MulAction.orbitRel.Quotient D V) k n (edgeEndOrbit o) (edgeEndOrbit t) ι
    (fun b => (u (ι b))⁻¹) (fun b => inv_ne_zero (hu0 _))
    (by
      intro z hz hzb
      obtain ⟨l, hl, hzl⟩ := (hflow z).1 hz
      have hlc : ∀ b, l (c (ι b)) = 0 := fun b => by
        have := hzb b
        rw [hzl] at this
        exact (mul_eq_zero.mp this).resolve_left (hu0 _)
      funext s
      rw [hzl, hH0c l hl hlc _ _ (edge_generator_smul_endpoint p hT (s, false)), mul_zero]
      rfl)
    (by
      intro z hz
      obtain ⟨l, hl, hzl⟩ := (hflow z).1 hz
      rw [← hsum l hl]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hzl, inv_mul_cancel_left₀ (hu0 _), hcus])
    (by
      intro a ha
      obtain ⟨l, hl, hla⟩ := hex a ha
      refine ⟨_, hfl l hl, fun b => ?_⟩
      show (u (ι b))⁻¹ * (u (ι b) * l (c (ι b))) = a b
      rw [inv_mul_cancel_left₀ (hu0 _), hcus, hla])
    (fun ω => two_le_valence_quotient_graph p hK hT hR hH0 ω)
    (by
      rintro s ⟨z, hz, hzs⟩
      obtain ⟨l, hl, hzl⟩ := (hflow z).1 hz
      have hls : ∃ l ∈ locallyConstantHomsZMod p D, l (c s) ≠ 0 := ⟨l, hl, fun h0 => hzs (by rw [hzl, h0, mul_zero])⟩
      exact ⟨hthree (s, false) hls, hthree (s, true) hls⟩)
  refine ⟨fun s => ?_, fun s b μ hs hall => ?_, ?_⟩
  · obtain ⟨z, hz, hzs⟩ := g1 s
    obtain ⟨l, hl, hzl⟩ := (hflow z).1 hz
    exact ⟨l, hl, fun h0 => hzs (by rw [hzl, h0, mul_zero])⟩
  · refine g2 s b (u s * μ * (u (ι b))⁻¹) hs (fun z hz => ?_)
    obtain ⟨l, hl, hzl⟩ := (hflow z).1 hz
    rw [hzl s, hzl (ι b), hall l hl, hcus, mul_assoc (u s * μ), inv_mul_cancel_left₀ (hu0 _)]
    ring
  · intro s s' s'' μ μ' h1 h2 h3 hs hs' hs'' hall
    obtain ⟨b, hb, hbb⟩ := g3 s s' s'' (u s' * μ * (u s)⁻¹) (u s'' * μ' * (u s)⁻¹) h1 h2 h3 hs hs'
      hs'' (fun z hz => by
        obtain ⟨l, hl, hzl⟩ := (hflow z).1 hz
        obtain ⟨e1, e2⟩ := hall l hl
        constructor
        · rw [hzl s', hzl s, e1, mul_assoc (u s' * μ), inv_mul_cancel_left₀ (hu0 _)]
          ring
        · rw [hzl s'', hzl s, e2, mul_assoc (u s'' * μ'), inv_mul_cancel_left₀ (hu0 _)]
          ring)
    refine ⟨b, hb, fun j j' hjj l hl hl1 hl0 h0 => ?_⟩
    refine hbb j j' hjj _ (hfl l hl) ?_ (fun a ha ha' => ?_) ?_
    · show (u (ι (b j)))⁻¹ * (u (ι (b j)) * l (c (ι (b j)))) = 1
      rw [inv_mul_cancel_left₀ (hu0 _), hcus, hl1]
    · show u (ι a) * l (c (ι a)) = 0
      rw [hcus, hl0 a ha ha', mul_zero]
    · show u s * l (c s) = 0
      rw [h0, mul_zero]
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
