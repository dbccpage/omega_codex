import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.CurveWithTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.UniformiserRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsModels

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ NuA)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ+ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ProfiniteInt₂ˣ} {g : ℕ}

def isCanonicalGeneratorAt (ε : ℕ+ → Qb p) (V : Place (Qb p) C.M) (O : ValuationSubring (AlgebraicClosure C.M)) (γ : GaM C.M) : Prop :=
  CurveSurfaceGroup.Ine V O γ ∧ ∀ (t : C.M) (m : ℕ+) (r : AlgebraicClosure C.M), IsUnif V t →
    r ^ (m : ℕ) = algebraMap C.M (AlgebraicClosure C.M) t →
    γ r = algebraMap C.M (AlgebraicClosure C.M) (algebraMap (Qb p) C.M (ε m)) * r

variable {V : Place (Qb p) C.M} {O0 O1 : ValuationSubring (AlgebraicClosure C.M)} {γ : GaM C.M}

theorem isCanonicalGeneratorAt_conj {a : GaM C.M} (hγ : isCanonicalGeneratorAt ε V O0 γ) (h1 : O1.comap (algebraMap C.M (AlgebraicClosure C.M)) = V.1)
    (ha : ∀ z : AlgebraicClosure C.M, z ∈ O0 ↔ a z ∈ O1) : isCanonicalGeneratorAt ε V O1 (a * γ * a⁻¹) := by
  have hi : ∀ z : AlgebraicClosure C.M, a (a⁻¹ z) = z := fun z => a.apply_symm_apply z
  refine ⟨CurveGroupType.SurfaceGroupStructure.inertia_conj_of_valuationSubring_iff hγ.1 h1 ha, fun t e r ht hr => ?_⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hγ.2 t e (a⁻¹ r) ht (by rw [← map_pow, hr, AlgEquiv.commutes]),
    map_mul, a.commutes, hi]

theorem stabilizes_iff_mem_procyclic_generator (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hγ : isCanonicalGeneratorAt ε V O1 γ) (d : F) :
    C.KeepsValuationSubring (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (ι d) ↔ d ∈ Cyc (C.π γ) := by
  have := charZero_curve_functionField (C := C)
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ C.M (AlgebraicClosure C.M)
  have hc := hI.2.2.2.1.1
  refine (stabilizes_comap_iff_exists_lift hI d).trans ⟨?_, fun hd => ?_⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact grp_map_mem C.π hc (ProLQuotientsDensityOne.RestrictionField.qc_gen hε hγ.1 hγ.2 hδ)
  · have h2 : Cyc (C.π γ) ≤ (valuationRingStabiliser O1).map C.π :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨γ, hγ.1.2, rfl⟩)
        (hc.isClosedMap _ (isClosed_stabilisesValuationRing O1))
    exact h2 hd

theorem exists_valuationSubring_canonical_generator (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (c : J) :
    ∃ (O1 : ValuationSubring (AlgebraicClosure C.M)) (γ : GaM C.M), isCanonicalGeneratorAt ε (C.b c) O1 γ ∧ PwA (y c) h (C.π γ) ∧
      C.IsPlaceWithCyclicStabiliser ι c (y c) (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) := by
  obtain ⟨γ, w, ⟨O0, h0⟩, hPw, hcj⟩ := hI.2.2.2.2.2.2.2.2.2.2 c
  obtain ⟨u, hu⟩ := isConj_iff.1 hcj
  obtain ⟨a, rfl⟩ := hI.2.2.2.1.2.1 u
  let O1 := O0.comap (a.symm : AlgebraicClosure C.M →+* AlgebraicClosure C.M)
  have ha : ∀ z : AlgebraicClosure C.M, z ∈ O0 ↔ a z ∈ O1 := fun z => by
    show _ ↔ a.symm (a z) ∈ O0
    rw [a.symm_apply_apply]
  have h1 : O1.comap (algebraMap C.M (AlgebraicClosure C.M)) = (C.b c).1 := by
    rw [← h0.1.1]
    ext m
    have := ha (algebraMap C.M (AlgebraicClosure C.M) m)
    rw [a.commutes] at this
    exact this.symm
  have h3 := isCanonicalGeneratorAt_conj (ε := ε) h0 h1 ha
  have h4 : C.π (a * γ * a⁻¹) = w := by rw [map_mul, map_mul, map_inv, hu]
  refine ⟨O1, _, h3, h4 ▸ hPw, ?_, fun d => ?_⟩
  · rw [← h1]
    rfl
  · rw [stabilizes_iff_mem_procyclic_generator hI hε h3, h4, procyclic_eq_of_profinitePow_unit hPw]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
