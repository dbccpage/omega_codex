import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res CurvesBelowTowersStatements

theorem sb_eq_inertia_images {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {M : IntermediateField K Ω}
    {C : Set (ValuationSubring M)} {h : Ge M →* Q} (hC : Cv M C) (hc : Continuous h) (hs : Function.Surjective h) {T e} (hT : Rep M h T e) :
    PlaceStabilizers (algebraicClosure K Ω) T.af = {H | ∃ V, IsPlaceTrivialOnConstants K V ∧ H = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}} := by
  have hi := (geometricGroup_comparison 2 K Ω M C hC).2.2.2.1
  have := hC.2.2.2.1
  have key : ∀ (O : Place (algebraicClosure K Ω) T.KK) V, IsPlaceTrivialOnConstants K V → (∀ z, e z ∈ V ↔ z ∈ O.1) →
      {d | ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O} = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} := fun O V hV hO => by
    refine Set.ext fun d => ⟨fun hd => ?_, ?_⟩
    · obtain ⟨s, rfl, hsV⟩ := rep_dec hc hs hT.1 hT.2 hd hO
      exact ⟨s, (hi V hV s).1 hsV, rfl⟩
    · rintro ⟨s, hsV, rfl⟩ z
      rw [← hO, ← hO, hT.2]
      exact (hi V hV s).2 hsV _
  refine Set.ext fun H => ⟨?_, ?_⟩
  · rintro ⟨O, rfl⟩
    obtain ⟨V, hV, hO⟩ := rep_up e O
    exact ⟨V, hV, key O V hV hO⟩
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨O, hO⟩ := rep_dn (L := M) e (fun a => (hT.1 _).2 fun s _ => s.1.commutes a) hV
    exact ⟨O, (key O V hV hO).symm⟩
end ProPGrothendieck.TowerLevels₃
