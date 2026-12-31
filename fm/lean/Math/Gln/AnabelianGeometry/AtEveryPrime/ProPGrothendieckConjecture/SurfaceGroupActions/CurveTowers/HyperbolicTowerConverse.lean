import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.HyperbolicTowerConverse
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestSurfaceQuotient
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.ProSigmaFreeGroups.FreeQuotientCusps
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.OpenImageReduction.SurfaceAndFreeGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels


namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_hyperbolic_curve_of_towerHasGroupType_atEveryPrime (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (M : IntermediateField K Ω) (C : Set (ValuationSubring M)) (h : Ge M →* Q) (ι : Nonempty (algebraicClosure K Ω →+* Qb p)) (c : Cv M C)
    (h1 : Continuous h) (h2 : Function.Surjective h) (h3 : NuS M C P ≤ h.ker) (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (e) (r : Rep M h T e)
    (n : (h.ker.map (Ge M).subtype).Normal) (t : TowerHasGroupTypeAtEveryPrime p P T) :
    ∃ D, Cv M D ∧ h.ker = NuS M D P ∧ ∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p} := by
  obtain ⟨⟨_, _, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω M C c P Q h h1 h2 h3
  obtain ⟨D, d, k, u, v⟩ : ∃ D : Set (ValuationSubring M), D.Finite ∧ h.ker = NuS M D P ∧ OpenImageReduction.IsProSigmaWithPrimeAtEveryPrime p P Q ∧ OpenImageReduction.IsSurfaceOrFreeProSigma P Q := by
    obtain ⟨g, a, b, s, f⟩ | ⟨m, s, f⟩ := t
    · exact ⟨∅, Set.finite_empty, ((ProSigmaSurfaceGroups.b1_of_atEveryPrime ProSigmaSurfaceGroups.res_main p P K Ω Q M C g a b h s.1 s.2.1 c s.2.2.1 h1 h2 h3 n).2.2.2.2 ι T e r).1 f,
        ⟨s.1, s.2.1, s.2.2.2⟩, .inl ⟨g, a, b, s.2.2.1⟩⟩
    · obtain ⟨D, d, k⟩ := (ProSigmaFreeGroups.aGK_of_openCurveProPFree_atEveryPrime ProSigmaFreeGroups.openCurveProPFree_holds p P Q m s K Ω M C h c h1 h2 h3 ι T e r).2 n f
      exact ⟨D, d, k, ⟨s.1, s.2.1, s.2.2.2⟩, .inr ⟨m, s.2.2.1⟩⟩
  obtain ⟨x, y, z⟩ := (OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier_atEveryPrime OpenImageReduction.scAtEveryPrime OpenImageReduction.sfAtEveryPrime p P Q u v).2.2.2
  obtain ⟨x, rfl⟩ := h2 x
  obtain ⟨y, rfl⟩ := h2 y
  refine ⟨D, ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, d⟩, k, x, y, fun o => z ?_⟩
  rw [klE] at o k
  simpa only [map_mul, map_inv] using klA (J := {1}) h h1 (fun s w => (k.ge (Subgroup.mem_sInf.2 fun _ U => U.2.2.2 w) : s ∈ h.ker)) o

theorem exists_marked_curve_of_towerHasGroupType_atEveryPrime : ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField K Ω) C (h : Ge M →* Q), 2 ≤ p → p ∈ P → Nonempty (algebraicClosure K Ω →+* Qb p) → Cv M C → Continuous h → Function.Surjective h → NuS M C P ≤ h.ker →
    ∀ T e, Rep M h T e → (h.ker.map (Ge M).subtype).Normal → TowerHasGroupTypeAtEveryPrime p P T → ∃ D, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P (PlaceStabilizers (algebraicClosure K Ω) T.af) M D h := by
  intro p _ P K Ω Q _ _ _ _ _ _ _ _ _ _ _ M C h _ _ ι c h1 h2 h3 T e r n t
  obtain ⟨D, d, k, z⟩ := exists_hyperbolic_curve_of_towerHasGroupType_atEveryPrime p P K Ω Q M C h ι c h1 h2 h3 T e r n t
  exact ⟨D, d, h1, h2, k, z, placeStabilizers_eq_image_inertia c h1 h2 r⟩

end ProPGrothendieck.TowerLevels₃
