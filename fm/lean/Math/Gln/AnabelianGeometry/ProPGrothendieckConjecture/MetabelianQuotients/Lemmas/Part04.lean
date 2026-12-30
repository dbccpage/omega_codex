import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
theorem compactGroupFirstProperty_holds : compactGroupFirstProperty := by
  intro p _ G _ _ _ _ _ _ T ⟨Q, _, _, _, _, _, _, g, a, b, q, U, i, hS, hF, qc, qs, qk, ie, ir⟩
  obtain ⟨hSt, B, hB⟩ := sta_holds p Q a b hS U ⊤ ⟨U, AlgHom.id _ _, hF, fun _ _ => rfl, top_le_iff.1 fun z _ => ⟨z, rfl⟩⟩
  obtain ⟨G1, H0, ρ1, ρ, r, -, ha, hs, h1, h2, h3⟩ := sec_holds p Q a b hS U B ⊤ hSt isOpen_univ
  have h4 : ClosedSurfaceTowers.H2G p ρ1 a b := fun σ => (hB _ _ _ (hs.1 σ)).2
  exact ⟨_, ClosedSurfaceTowers.CompleteCurveRecognition.as_arith h1 hS.2.2 ha h4 h2, q, hS, h3, qc, qs, (by simpa using qk : q.ker ≤ D2 (⊤ : Subgroup Q)), U, i, r, hF, ie, ir,
    loc_sc hs (Finset.empty_subset _)⟩

theorem secondDerived_mono {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V W : Subgroup F} (h : V ≤ W) : D2 V ≤ D2 W :=
  have h1 := Subgroup.topologicalClosure_mono (Subgroup.commutator_mono h h)
  Subgroup.topologicalClosure_mono (Subgroup.commutator_mono h1 h1)

theorem towerGroupProPFinitelyGenerated_holds : towerGroupProPFinitelyGenerated := by
  classical
  intro p _ k _ _ _ G _ _ _ _ _ _ T N ⟨Q, _, _, _, _, _, _, g, a, b, q, U, i, hS, hF, qc, qs, qk, ie, ir⟩
  refine ⟨hS.1, proP_of_surjective_from_openSubgroup hS.2.1 (V := ⊤) isOpen_univ (q.comp (Subgroup.subtype ⊤)) (qc.comp continuous_subtype_val)
    fun y => (qs y).elim fun x hx => ⟨⟨x, trivial⟩, hx⟩, ?_, fun N' h => ⟨Q, _, _, _, inferInstance, inferInstance, inferInstance, g, a, b, q, U, i, hS, hF, qc, qs,
      qk.trans (secondDerived_mono (Subgroup.comap_mono h)), ie, ir⟩⟩
  obtain ⟨s, hs⟩ := ClosedSurfaceTowers.CompleteCurveRecognition.as_fg hS.2.1 hS.2.2
  refine ⟨s.image q, top_le_iff.1 fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := qs y
  have : (Subgroup.closure (s : Set Q)).topologicalClosure ≤ (Subgroup.closure (s.image q : Set G)).topologicalClosure.comap q :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z hz => Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (by simpa using ⟨z, hz, rfl⟩))) ((Subgroup.isClosed_topologicalClosure _).preimage qc)
  exact this (hs ▸ Subgroup.mem_top x)
end ProPGrothendieck.MetabelianQuotients
