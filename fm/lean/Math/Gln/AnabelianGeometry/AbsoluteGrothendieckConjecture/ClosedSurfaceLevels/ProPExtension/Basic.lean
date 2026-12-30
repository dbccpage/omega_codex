import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.WeightCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.QuotientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient (normal_le_extensionNormaliser exists_proP_quotient_extension finiteOrbit_iff_of_proP_quotient WE_of_proP_quotient)

theorem level_proP_extension_of_invariants (hNum : QuotientGenusAndHomologyAction p) : Quo_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x ⟨hΓ, hπ, hs, h1, h3, hP, ⟨U, hU, hH⟩, hW⟩ N hN
  have := as_cpt p hπ
  obtain ⟨Ω, hΩ, eΩ⟩ := isOpen_induced_iff.1 hN
  have hC : IsOpen {e : E | (π e : padicAbsGaloisGroup p) ∈ U} := hU.preimage (continuous_subtype_val.comp hπ)
  obtain ⟨W0, hW0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hΩ.inter hC) ⟨by
      change (1 : π.ker) ∈ Subtype.val ⁻¹' Ω
      rw [eΩ]; exact N.one_mem, by
    change (π 1 : padicAbsGaloisGroup p) ∈ U
    rw [map_one]; exact U.one_mem⟩
  have := W0.isNormal'
  have hWN : ∀ f : π.ker, (f : E) ∈ W0.toSubgroup → f ∈ N := fun f hf => by
    change f ∈ (N : Set π.ker)
    rw [← eΩ]; exact (hW0 hf).1
  refine ⟨Subgroup.isOpen_mono (normal_le_extensionNormaliser p hWN) W0.isOpen, ?_⟩
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hle, hQ, hd⟩ := exists_proP_quotient_extension p hΓ hπ hs hN W0.toSubgroup W0.isOpen hWN
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := id hQ
  have := as_cpt p q4
  have hpro := ((largest_proL_quotient_holds p π.ker N hN).2 π1.ker q q10).1
  obtain ⟨⟨g1, α1, β1, hS⟩, hT⟩ := hNum π.ker g n α β x N π1.ker q h1 h3 hP hN q10
  subst h1
  refine ⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, g1, 0, α1, β1,
    NodalSurfaceGroup.nl _, Fin.elim0, Fin.elim0, hle, hQ, fun c => c.elim0, fun b => b.elim0,
    ⟨q3, q4, q5, hpro, hS, fun h => ?_, WE_of_proP_quotient p hπ hN hQ hpro hW⟩, finiteOrbit_iff_of_proP_quotient p largest_proL_quotient_holds hπ hN hle hQ⟩
  obtain ⟨e, rfl⟩ := q7 h
  have he : (π e : padicAbsGaloisGroup p) ∈ U := by
    obtain ⟨u, -, w, hw, e1⟩ := hd e e.2
    rw [e1, map_mul, show π (u : E) = 1 from u.2, one_mul]
    exact (hW0 hw).2
  rw [show chE π1 (Q e) = chE π (e : E) by simp only [chE, q8]]
  refine ((hT g1 0 α1 β1 _ hS).2 (MulAut.conjNormal (e : E)) (MulAut.conjNormal (Q e)) _ (continuous_conjNormal_ker₂ π _)
    (continuous_conjNormal_ker₂ π1 _) (fun f => ?_) (PuncturedLineGroup.Cv.quotient_map_conjNormal hQ e)).1 (hH e he)
  rw [← conjNormal_mem_cE_iff π (e : E) (X := N) (a := f), (mem_extNormaliser_iff_conj_eq π).1 (hle e.2)]

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension
