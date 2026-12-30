import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.RegularCrossedMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.FromPresentations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
noncomputable section
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing

variable (p : ℕ) [Fact p.Prime]

theorem fr_CorZero : transferFromSmallNormalVanishes p := by
  intro F _ _ _ _ _ _ g a b hP hS U hUo hUn
  classical
  have hSurfF : Surf p (⊤ : Subgroup F) := ⟨g, a, b, hS⟩
  have hSurfU : Surf p U := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hSurfF U hUo
  have hAb : HasAbelianisationCoordinates p U := AbsoluteGrothendieck.SecondMomentDistributions.MM.hasAbelianisationCoordinates_of_surface p hUo hSurfU
  obtain ⟨K, hKeq, hKo⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isOpen_subgroup_eq_levelSubgroup p hUo hAb 1
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hKo K.one_mem
  let U' : Subgroup F := N0.toSubgroup
  have hU'o : IsOpen (U' : Set F) := N0.isOpen'
  have hU'n : U'.Normal := N0.isNormal'
  have hU'K : ∀ x ∈ U', x ∈ NN p 1 U := by
    intro x hx
    have := hN0 hx
    rw [hKeq] at this
    exact this
  have hle : U' ≤ U := fun x hx => (hU'K x hx).1
  refine ⟨U', hU'o, hU'n, hle, ?_⟩
  intro hFI ϕ hϕlc h
  obtain ⟨g1, a1, b1, hS1⟩ := hSurfU
  obtain ⟨g2, a2, b2, hS2⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hSurfF U' hU'o
  obtain ⟨ℓ, hℓ, hdual⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_surfaceForm_eq_eval p hS1 h.2
  have hred : ∀ x ∈ U', PadicInt.toZMod (ℓ x) = 0 := by
    intro x hx
    have hn := (hU'K x hx).2 ℓ hℓ
    have hlt : ‖ℓ x‖ < 1 := lt_of_le_of_lt hn (by
      rw [zpow_neg, Nat.cast_one, zpow_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    have hmem : ℓ x ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.mem_nonunits.mpr hlt
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmem
  let j : U' → U'.subgroupOf U := fun x => ⟨⟨x, hle x.2⟩, Subgroup.mem_subgroupOf.mpr x.2⟩
  have hj : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let l' : F → ZMod p := fun x => if hx : x ∈ U' then Multiplicative.toAdd (ϕ (j ⟨x, hx⟩)) else 0
  have hl' : isLocallyConstantHomOn p U' l' := by
    constructor
    · have : (fun x : U' => l' x) = fun x => Multiplicative.toAdd (ϕ (j x)) := by
        funext x
        simp only [l', dif_pos x.2]
      rw [this]
      exact (hϕlc.comp_continuous hj).comp Multiplicative.toAdd
    · intro x hx y hy
      simp only [l', dif_pos hx, dif_pos hy, dif_pos (U'.mul_mem hx hy)]
      rw [← toAdd_mul, ← map_mul]
      rfl
  have hϕl' : ∀ x : U'.subgroupOf U, Multiplicative.toAdd (ϕ x) = l' ((x : U) : F) := by
    intro x
    simp only [l', dif_pos (Subgroup.mem_subgroupOf.mp x.2)]
    rfl
  have := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.transferModP_holds p F hP U U' hle hU'o g1 g2 a1 b1 a2 b2 hS1 hS2 ℓ h hℓ hdual hred
    l' hl' ϕ hϕl'
  exact toAdd_eq_zero.mp this

theorem fr_V0s : surfaceRegularCrossedMapsCoboundary p := fr_V0_of p (fr_CorZero p)

theorem isMeasureCoboundary_of_free_surfaceGroup : ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction F X] [ContinuousSMul F X], (∀ (g : F) (x : X), g • x = x → g = 1) →
      ∀ u : F → zmodMeasure p X, isZModMeasureCrossedMap p u → isMeasureCoboundary p u :=
  crossedMapsCoboundarySurfaceGroup_holds p (fr_V0s p)

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
