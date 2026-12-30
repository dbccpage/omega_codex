import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.EdgeMeasure

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tr_conn_main : ConnectednessViaSurjection p := by
  intro F _ _ _ _ _ _ k c V _ _ _ _ _ _ o t hT R r ωs xs hR E _ _ _ π hπ hπs β hβ hβs hβe
  choose ωf xf hxf using hR.1
  let A : V → ZMod p := fun w => β (ωf w) (π (xf w))
  have hA : ∀ ω x, A (x • r ω) = β ω (π x) := by
    intro ω x
    obtain ⟨w, hw⟩ : ∃ w, x • r ω = w := ⟨_, rfl⟩
    rw [hw]
    have h1 : ((xf w)⁻¹ * x) • r ω = r (ωf w) := by
      rw [mul_smul, hw]
      exact inv_smul_eq_iff.2 (hxf w).symm
    have hω : ω = ωf w := hR.2.1 _ _ _ h1
    subst hω
    have hd : x⁻¹ * xf w ∈ stabilizer F (r (ωf w)) := by
      show (x⁻¹ * xf w) • r (ωf w) = r (ωf w)
      rw [mul_smul, hxf]
      exact inv_smul_eq_iff.2 hw.symm
    show β (ωf w) (π (xf w)) = β (ωf w) (π x)
    rw [← hβs _ (π x) _ hd, ← map_mul, mul_inv_cancel_left]
  let m : F × Fin R → V := fun z => z.1 • r z.2
  have hmc : Continuous m := continuous_fst.smul (continuous_of_discreteTopology.comp continuous_snd)
  have hms : Function.Surjective m := fun w => ⟨(xf w, ωf w), hxf w⟩
  have hq := hmc.isClosedMap.isQuotientMap hmc hms
  have hAl : IsLocallyConstant A := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro a
    rw [← hq.isOpen_preimage]
    have e : m ⁻¹' (A ⁻¹' {a}) = (fun z : F × Fin R => β z.2 (π z.1)) ⁻¹' {a} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, m, hA]
    rw [e]
    have hl : IsLocallyConstant (fun z : F × Fin R => β z.2 (π z.1)) := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro b
      have e2 : (fun z : F × Fin R => β z.2 (π z.1)) ⁻¹' {b} =
          ⋃ ω : Fin R, ((fun x => β ω (π x)) ⁻¹' {b}) ×ˢ {ω} := by
        ext ⟨x, ω⟩
        simp
      rw [e2]
      exact isOpen_iUnion fun ω =>
        (((hβ ω).comp_continuous hπ).isOpen_fiber b).prod (isOpen_discrete _)
    exact hl.isOpen_fiber a
  obtain ⟨s, hs⟩ := hT.2.2.2.2.2.1 ⟨A, hAl⟩ (fun e => by
    show A (t e) = A (o e)
    rw [edge_eq_out_smul_baseEdge c e, hT.2.2.2.1, hT.2.2.1]
    have ht : baseEdgeEndpoint c o t (e.1, true) = t (baseEdge c e.1) := rfl
    have ho : baseEdgeEndpoint c o t (e.1, false) = o (baseEdge c e.1) := rfl
    rw [← ht, ← ho, ← hR.2.2, ← hR.2.2, ← mul_smul, ← mul_smul, hA, hA, map_mul, map_mul]
    exact (hβe e.1 (π (Quotient.out e.2))).symm)
  have hv : ∀ ω z, β ω z = s := by
    intro ω z
    obtain ⟨x, rfl⟩ := hπs z
    rw [← hA]
    exact hs _
  intro ω ω' z z'
  rw [hv, hv]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
