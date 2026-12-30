import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestSurfaceQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.FreeQuotientCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.OpenCurveFreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceAndFreeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula

namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_hyperbolic_curve_of_towerHasGroupType (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (M : IntermediateField K Ω) (C : Set (ValuationSubring M)) (h : Ge M →* Q) (ι : Nonempty (algebraicClosure K Ω →+* Qb p)) (c : Cv M C)
    (h1 : Continuous h) (h2 : Function.Surjective h) (h3 : NuS M C P ≤ h.ker) (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (e) (r : Rep M h T e)
    (n : (h.ker.map (Ge M).subtype).Normal) (t : TowerHasGroupType p P T) :
    ∃ D, Cv M D ∧ h.ker = NuS M D P ∧ ∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p} := by
  obtain ⟨⟨_, _, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω M C c P Q h h1 h2 h3
  obtain ⟨D, d, k, u, v⟩ : ∃ D : Set (ValuationSubring M), D.Finite ∧ h.ker = NuS M D P ∧ OpenImageReduction.IsProSigmaWithOddPrime p P Q ∧ OpenImageReduction.IsSurfaceOrFreeProSigma P Q := by
    obtain ⟨g, a, b, s, f⟩ | ⟨m, s, f⟩ := t
    · exact ⟨∅, Set.finite_empty, ((ProSigmaSurfaceGroups.b1_of ProSigmaSurfaceGroups.res_main p P K Ω Q M C g a b h s.1 s.2.1 c s.2.2.1 h1 h2 h3 n).2.2.2.2 ι T e r).1 f,
        ⟨s.1, s.2.1, s.2.2.2⟩, .inl ⟨g, a, b, s.2.2.1⟩⟩
    · obtain ⟨D, d, k⟩ := (ProSigmaFreeGroups.aGK_of_openCurveProPFree ProSigmaFreeGroups.openCurveProPFree_holds p P Q m s K Ω M C h c h1 h2 h3 ι T e r).2 n f
      exact ⟨D, d, k, ⟨s.1, s.2.1, s.2.2.2⟩, .inr ⟨m, s.2.2.1⟩⟩
  obtain ⟨x, y, z⟩ := (OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier OpenImageReduction.sc OpenImageReduction.sf p P Q u v).2.2.2
  obtain ⟨x, rfl⟩ := h2 x
  obtain ⟨y, rfl⟩ := h2 y
  refine ⟨D, ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, d⟩, k, x, y, fun o => z ?_⟩
  rw [klE] at o k
  simpa only [map_mul, map_inv] using klA (J := {1}) h h1 (fun s w => (k.ge (Subgroup.mem_sInf.2 fun _ U => U.2.2.2 w) : s ∈ h.ker)) o
theorem placeStabilizers_eq_image_inertia {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    {M : IntermediateField K Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q} (c : Cv M C)
    (h1 : Continuous h) (h2 : Function.Surjective h) {T : BranchedGaloisCover (algebraicClosure K Ω) Q} {e} (r : Rep M h T e) :
    PlaceStabilizers (algebraicClosure K Ω) T.af = {H | ∃ V, IsPlaceTrivialOnConstants K V ∧ H = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}} := by
  obtain ⟨-, -, -, hi, -⟩ := geometricGroup_comparison 2 K Ω M C c
  have := c.2.2.2.1
  have u : ∀ (O : ResiduesAndForms.C.Res.Place (algebraicClosure K Ω) T.KK) V, IsPlaceTrivialOnConstants K V → (∀ z, e z ∈ V ↔ z ∈ O.1) →
      {d | ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O} = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} := fun O V a b => Set.ext fun d =>
    ⟨fun m => let ⟨s, s1, s2⟩ := rep_dec h1 h2 r.1 r.2 m b; ⟨s, (hi V a s).1 s2, s1⟩,
      fun ⟨s, m, o⟩ z => by rw [← o, ← b, ← b, r.2]; exact (hi V a s).2 m _⟩
  refine Set.ext fun H => ⟨fun ⟨O, o⟩ => ?_, fun ⟨V, a, o⟩ => ?_⟩
  · obtain ⟨V, a, b⟩ := rep_up e O
    exact ⟨V, a, o.trans (u O V a b)⟩
  · obtain ⟨O, b⟩ := rep_dn (L := M) e (fun x => (r.1 _).2 fun s _ => s.1.commutes x) a
    exact ⟨O, o.trans (u O V a b).symm⟩
theorem exists_marked_curve_of_towerHasGroupType : ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField K Ω) C (h : Ge M →* Q), p ≠ 2 → p ∈ P → Nonempty (algebraicClosure K Ω →+* Qb p) → Cv M C → Continuous h → Function.Surjective h → NuS M C P ≤ h.ker →
    ∀ T e, Rep M h T e → (h.ker.map (Ge M).subtype).Normal → TowerHasGroupType p P T → ∃ D, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P (PlaceStabilizers (algebraicClosure K Ω) T.af) M D h := by
  intro p _ P K Ω Q _ _ _ _ _ _ _ _ _ _ _ M C h _ _ ι c h1 h2 h3 T e r n t
  obtain ⟨D, d, k, z⟩ := exists_hyperbolic_curve_of_towerHasGroupType p P K Ω Q M C h ι c h1 h2 h3 T e r n t
  exact ⟨D, d, h1, h2, k, z, placeStabilizers_eq_image_inertia c h1 h2 r⟩
end ProPGrothendieck.TowerLevels₃
