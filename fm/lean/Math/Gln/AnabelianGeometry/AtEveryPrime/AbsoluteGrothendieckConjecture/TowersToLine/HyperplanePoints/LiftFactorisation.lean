import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.LiftFactorisation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem pt_unif_atEveryPrime (A : ArithAtEveryPrime X) (U : Subgroup (padicInertiaSubgroup p)) (hUo : IsOpen (U : Set (padicInertiaSubgroup p)))
    (hle : U ≤ X.H0) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∃ W' : Subgroup X.F, IsOpen (W' : Set X.F) ∧
      ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ U → ∀ f ∈ W', X.ρ u f ∈ W := by
  have hUc : IsCompact (U : Set (padicInertiaSubgroup p)) := (U.isClosed_of_isOpen hUo).isCompact
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  let j : U → A.G1 := fun u => ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp (hle u.2)⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hK : IsCompact (Set.range j) := isCompact_range hj
  let f : A.G1 × X.F → X.F := fun q => A.ρ1 q.1 q.2
  have hn : IsOpen (f ⁻¹' (W : Set X.F)) := hW.preimage A.cont
  have hsub : Set.range j ×ˢ ({1} : Set X.F) ⊆ f ⁻¹' (W : Set X.F) := by
    rintro ⟨g, y⟩ ⟨-, hy⟩
    have hy1 : y = 1 := hy
    subst hy1
    show A.ρ1 g 1 ∈ W
    rw [map_one]
    exact W.one_mem
  obtain ⟨u0, v, -, hv, hKu, h1v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hn hsub
  obtain ⟨c, hc, h1c, hcv⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (h1v (Set.mem_singleton 1)) hv
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hc h1c
  refine ⟨H.toSubgroup, H.isOpen, fun u hu y hy => ?_⟩
  let g : A.G1 := ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp u.2⟩
  have hg : g ∈ Set.range j := ⟨⟨_, hu⟩, rfl⟩
  have h := huv (Set.mk_mem_prod (hKu hg) (hcv (hH hy)))
  rw [← A.res u g rfl]
  exact h

end

end AbsoluteGrothendieck.TowerFormsPoints.PT
