import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FinitelyFixedStatements

noncomputable section
namespace ProPGrothendieck.IR
theorem exists_restrict_to_algebraicClosure {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (K : Subfield k) [Algebra.IsAlgebraic K k] (s : Ω ≃+* Ω)
    (h : ∀ z ∈ K, s (algebraMap k Ω z) = algebraMap k Ω z) : ∃ σ : k ≃+* k, ∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z) := by
  have : IsAlgClosure K k := ⟨inferInstance, inferInstance⟩
  let t : Ω ≃ₐ[K] Ω := { s with commutes' := fun z => h z z.2 }
  exact ⟨(t.restrictNormal k).toRingEquiv, fun z => (t.restrictNormal_commutes k z).symm⟩

theorem finitelyFixedComplexBases_of (sk : SubPadicSubfieldExists) (ca : AlgClosedBaseCase) (fb1 : ArithmeticActionOneLayer) : FinitelyFixedComplexBases := by
  intro p _ k _ _ _ hp hk Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g a b hs hU
  obtain ⟨K, hK, hS⟩ := sk p k hk
  have hb := fb1 p k K hp hS Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b hs hU
  have hc := ca p k hp hk Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b hs hU
  refine ⟨fun ⟨⟨S, hr⟩, hg⟩ => hb.1 ⟨⟨S, fun s hs1 hs2 => ?_⟩, hg⟩, fun h => ⟨hc h.1, (hb.2 h).2⟩⟩
  obtain ⟨σ, hσ⟩ := exists_restrict_to_algebraicClosure K s hs2
  exact hr s σ hs1 hσ
end ProPGrothendieck.IR
