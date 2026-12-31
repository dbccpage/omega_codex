import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
open AbsoluteGrothendieck.ProcyclicUniformWeights (MaxCyc ConjCyc)

theorem noStableClassDictionary_of_extensionDictionary_atEveryPrime : ExtensionDictionaryAtEveryPrime → NoStableClassDictionaryAtEveryPrime := by
  intro hDI p _ Y Z φ hE hφ
  obtain ⟨c1, c2, hP, hS, -⟩ := hDI p Y Z φ hE hφ
  have : CompactSpace Z.pr.rangeRestrict.ker := ⟨by
    rw [← φ.surjective.range_eq]
    exact isCompact_range c1⟩
  obtain ⟨m1, m2, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p _ Y.g _ _ hP hS
  have k : ∀ e q, φ (Z.κ e q) = MulAut.conjNormal e (φ q) := fun e q => Subtype.ext (by
    rw [hφ, (Z.inn e q).1, MulAut.conjNormal_apply, hφ])
  have h := not_exists_openSubgroup_cyc_iff_maxCyc_infinite_orbit (F := Z.pr.rangeRestrict.ker) MulAut.conjNormal
    (fun e => continuous_induced_rng.2 (show Continuous fun x : Z.pr.rangeRestrict.ker => e * x * e⁻¹ by fun_prop))
    (fun x => continuous_induced_rng.2 (show Continuous fun e : Z.E => e * x * e⁻¹ by fun_prop)) m1 m2
  constructor
  · rintro hN c hc - ⟨S, hS⟩
    refine h.1 ?_ c hc ⟨S, fun γ => hS γ _ rfl⟩
    rintro x hx ⟨U, hU⟩
    obtain ⟨x, rfl⟩ := φ.surjective x
    refine hN x (by rintro rfl; exact hx (map_one φ)) ⟨U, fun e _ he => ?_⟩
    obtain ⟨q, hq⟩ := hU e he
    have := map_mem_cyc_map₄ φ.symm c2 hq
    rw [← k] at this
    exact ⟨φ.symm q, by simpa using this⟩
  · rintro hN x hx ⟨U, hU⟩
    refine h.2 ?_ (φ x) (by simpa using hx) ⟨U, fun e he => ?_⟩
    · rintro c hc ⟨S, hS⟩
      refine hN c hc ?_ ⟨S, fun γ c' e => ?_⟩
      · rintro ⟨i, -⟩
        exact i.elim0
      · obtain rfl : c' = MulAut.conjNormal γ c := Subtype.ext e
        exact hS γ
    · obtain ⟨q, hq⟩ := hU e trivial he
      have := map_mem_cyc_map₄ φ c1 hq
      rw [k] at this
      exact ⟨φ q, by simpa using this⟩

end ProPGrothendieck.SurfaceActionWeightCriterion
