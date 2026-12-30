import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateJetWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.ActionAndMarking

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
theorem marking_generators_loop_inv {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X) : CuspedSurfaceGroupWeights.MarkSys p (M.z ∘ .inl) (M.z ∘ .inr) fun _ : Fin 1 => M.x⁻¹ := by
  have r : ∀ {P : Type} [Group P] (a b : Fin M.C.g → P) (ξ : Fin 1 → P), CuspedSurfaceGroupWeights.rel a b ξ = 1 ↔ (rel a b)⁻¹ = ξ 0 := fun a b ξ => by
    rw [inv_eq_iff_mul_eq_one]; simp [CuspedSurfaceGroupWeights.rel, rel]
  refine ⟨le_rfl, by have := M.C.sf.1; omega, (r _ _ _).2 (congrArg _ M.lop.1.symm), fun P _ _ g a b ξ h => (existsUnique_congr fun t => and_congr_right fun _ => ?_).1 (X.fr P g (Sum.elim a b ∘ M.e.symm))⟩
  rw [← M.e.surjective.right_cancellable, funext_iff, Sum.forall, ← and_assoc]
  simp only [Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, iff_self_and]
  rintro ⟨u, v⟩ c
  rw [Subsingleton.elim c 0, ← (r _ _ _).1 h, map_inv, OnePunctureFrame.x, M.lop.1, ProSigmaSurfaceGroups.map_surfaceRel, ← funext u, ← funext v]; rfl
theorem freePresentationWeights_of_extendedJets : FamilyOperatorExists → JordanDecomposition₂ → OnePunctureCommutingDerivation → MetabelianMultiplicationProperty → PunctureLoopGood → TraceVanishingOfRigid → IntegralWeightsOfTraceVanishing → G1 → UniformWeightsOfMetabelian₂ → WW := by
  intro op jd ni mb go uu iw g1 jj p _ X M H s Θ Θ' Ξ h r h' r' k k'
  obtain ⟨ν, a, b, c⟩ := jd p X Θ h.2.2.2.1
  obtain ⟨T, o, -⟩ := op p X 0 ν b
  have m := mb p X ν T b o (ni p X M ν T b (c r) o)
  have i := iw p X M H s Θ Θ' Ξ h r h' r' k k' (uu p _ H _ Θ' h' _ _ M.auxiliaryFullCondition.1 r' (go p X M))
  have g := g1 p X H s Θ h ν T a b o m i
  refine ⟨g, AbsoluteGrothendieck.HodgeTateJetWeights.allMarked_eigenbases p H X.Q _ _ _ _ _ _ ⟨⟨X.odd, h.1, X.pro, CrossedProductExtension.InertiaSection.freeP_top_of_markSys p (marking_generators_loop_inv M), X.con.2.2.comp (h.2.1.prodMap continuous_id), g⟩, marking_generators_loop_inv M,
    fun _ => ⟨M.u.comp invMonoidHom, M.con.1.comp continuous_inv, map_inv M.u _, fun t => ⟨1, ?_⟩⟩⟩ (jj p X H s Θ h ν T a b o m i)⟩
  simp [M.lop.2, h.2.2.1]
end ProPGrothendieck.SurfaceGroupOuterActions.K
