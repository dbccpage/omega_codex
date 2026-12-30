import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
theorem lf_of (i : OneGroupForAllLayers) (rd : GroupTupleAuxiliaryLemma) (pc : GroupTupleSecondLemma) (pw : LayerAuxStatement) : LF := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo g me
  refine (i p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo g).imp fun T t γ o ε pa => ?_
  obtain ⟨k, k', u, v, w⟩ := t γ o ε pa
  obtain ⟨q, s⟩ := pw p Q r x hp fe k fun y => pc p Q r x hp fe y _ fun S z => by
    obtain ⟨S', l, z', n⟩ := rd p Q r x hp fe S z
    obtain ⟨O, l', m⟩ := me S' z'
    exact (w S' O n l' m).imp fun q o => l (o y)
  exact ⟨k' q, fun y => (u y).imp fun z o => ⟨o.1, by beta_reduce; rw [← v, s, map_mul k', map_mul k', map_inv k', o.2]⟩⟩
theorem openCurveAtPlaceIsCurve_of (lf : LF) (d3 : D3) : OpenCurveAtPlaceIsCurve := fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo g me =>
  d3 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo (lf p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo g me)
theorem e1_of (se : OneLevelConclusion) (tp : MarkedLevelLemma) (d3 : D3) : E1 := fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo g me =>
  d3 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo (tp p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo g
    (me.mono fun _ o => o.imp fun l o => ⟨o.1, se p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo l o.2⟩))
end ProPGrothendieck.CurveTowers.A
