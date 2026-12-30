import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.WeightCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.QuotientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GluingAndThickness

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient (finiteOrbit_iff_of_proP_quotient WE_of_proP_quotient)
open AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection (sh_node sh_h2 kerRestrictEquiv pb)
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem (tp)

theorem inertiaChiOnH2CofinalCircles_of_num0 (hNum : QuotientGenusAndHomologyAction p) : InertiaActionStatement₂ p := by
  intro hp Γ E _ _ _ _ _ _ π g α β x hΓ hπ hs hg hP hW ⟨U0, hU0, hH⟩ hC
  have := as_cpt p hπ
  have hk : ∀ U : Subgroup π.ker, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U → ∀ (e : E) (f : π.ker), MulAut.conjNormal e f ∈ U ↔ f ∈ U :=
    fun U hU e f => ⟨fun h => by simpa using hU.2 e⁻¹ _ h, hU.2 e f⟩
  refine ⟨⟨hΓ, hπ, hs, rfl, by omega, hP, ?_, hW⟩, fun N hN => ?_⟩
  · obtain ⟨U, -, hU, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, hc⟩ := hC ⊤ isOpen_univ
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := id hQ
    have := as_cpt p q4
    have hpro := ((largest_proL_quotient_holds p π.ker U hU.1).2 π1.ker q q10).1
    obtain ⟨⟨g1, α1, β1, hS⟩, hT⟩ := hNum π.ker g 0 α β x U π1.ker q rfl (by omega) hP hU.1 q10
    have key : ∀ e : EU, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp α) (tp β) (MulAut.conjNormal (e : E)) (chE π e) ↔
        NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp α1) (tp β1) (MulAut.conjNormal (Q e)) (chE π1 (Q e)) := fun e => by
      rw [show chE π1 (Q e) = chE π (e : E) by simp only [chE, q8]]
      exact (hT g1 0 α1 β1 _ hS).2 (MulAut.conjNormal (e : E)) (MulAut.conjNormal (Q e)) _ (continuous_conjNormal_ker₂ π _)
        (continuous_conjNormal_ker₂ π1 _) (hk U hU e) (PuncturedLineGroup.Cv.quotient_map_conjNormal hQ e)
    obtain ⟨Γ0, a0, b0, hle, -, h0, -, hab⟩ := NodalSurfaceGroup.circleSectionCyclotomicAction_holds p hp Γ1 E1 π1 g1 (tp α1) (tp β1)
      ⟨q3, q4, q5, hpro, hS.2, ⟨U0, hU0, fun e1 h1 h2 => by
        obtain ⟨e, rfl⟩ := q7 e1
        rw [q8] at h1 h2
        exact (key e).1 (hH e h1 h2)⟩, WE_of_proP_quotient p hπ hU.1 hQ hpro hW⟩ hc
    refine ⟨Γ0, h0.1, fun e he => ?_⟩
    obtain ⟨e1, h1⟩ := q5 ⟨_, hle he⟩
    obtain ⟨e', rfl⟩ := q7 e1
    have h2 : π e' = π e := Subtype.ext ((q8 e').symm.trans (congrArg Subtype.val h1))
    have h3 : Q e' ∈ NodalSurfaceGroup.Over π1 Γ0 := by
      change ((π1 (Q e') : Γ1) : padicAbsGaloisGroup p) ∈ Γ0
      rw [h1]; exact he
    have c1 : Continuous (kerRestrictEquiv π1 Γ0) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have h4 := sh_h2 (kerRestrictEquiv π1 Γ0).symm c1 (θ := MulAut.conjNormal (Q e')) (fun z => Subtype.ext rfl)
      (h0.2.2.2.2.2.1 ⟨_, h3⟩)
    rw [show pb (kerRestrictEquiv π1 Γ0).symm a0 = tp α1 from funext fun i => Subtype.ext (Subtype.ext (hab i).1),
      show pb (kerRestrictEquiv π1 Γ0).symm b0 = tp β1 from funext fun i => Subtype.ext (Subtype.ext (hab i).2)] at h4
    have h5 := (key e').2 h4
    have h6 : e * (e' : E)⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel]
    have h7 : ∀ z : π.ker, MulAut.conjNormal e z = ⟨_, h6⟩ * MulAut.conjNormal (e' : E) z * ⟨_, h6⟩⁻¹ :=
      fun z => Subtype.ext (by simp [mul_assoc])
    intro l l' hl hl'
    simp only [h7, ActionOnDouble.phi_conj p hl, ActionOnDouble.phi_conj p hl']
    rw [h5 l l' hl hl', chE, chE, h2]
  · obtain ⟨U, hle, hU, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, c, G3, s, hc, ho, -, hs⟩ := hC N hN
    have := as_cpt p hQ.2.2.2.1
    refine ⟨U, hle, hU, π1.ker, _, _, inferInstance, inferInstance, inferInstance, inferInstance, q, c,
      hQ.2.2.2.2.2.2.2.2.2, hc, (finiteOrbit_iff_of_proP_quotient p largest_proL_quotient_holds hπ hU.1 (fun e _ => (mem_extNormaliser_iff_conj_eq π).2 ?_) hQ c).2
        (sh_node hQ.2.2.2.1 ho hs)⟩
    ext a
    rw [mem_cE_iff, hk U hU]

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
