import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Assembly.Levels

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain hiding TowerWithResidualKernel
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup AbsoluteGrothendieck.PuncturedLineGroup.Cv
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem profinite_converse_of_proP_converse (hU : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hH : SecondHomologyConditionTransfer p) (hL : Lvl_Cut p) (hT : CurveGroupType.TypeTheorem)
    (C : ExtensionCondition p) (hC : ProPLocalConverse p C) : Conv p C := by
  intro hp Γ E _ _ _ _ _ _ π g hΓ hπ hs hg hE
  have := as_cpt p hπ
  have h1 : ∃ α β : Fin g → π.ker, PreAll α β (nil π.ker) := by
    obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, ⟨rfl, q2, q3, q4, q5, q6, -⟩, -, hF⟩ := hE
    obtain ⟨α, β, x, -, t1, -⟩ := hT (Qb p) M π.ker 0 b S ρ (CurveGroupType.SurfaceGroupStructure.as_card p) ⟨q2, q3⟩
      ⟨q4, q5, fun γ => ⟨hF trivial γ, q6 γ⟩⟩
    obtain rfl : x = nil _ := Subsingleton.elim _ _
    exact ⟨α, β, t1⟩
  have key : ∀ (α β : Fin g → π.ker) (U : Subgroup π.ker) (EU : Subgroup E), PreAll α β (nil π.ker) → IsOpenNormalInExtension p π U →
      IsOpen (EU : Set E) → (∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) →
      Lev p C π U ∧ (EU = ⊤ → H2E p π (tp α) (tp β)) := fun α β U EU hP hN ho hm => by
    obtain ⟨Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, hc⟩ := hL hp Γ E π g α β U EU hΓ hπ hs hg hP hE hN ho hm
    have hQ' := hQ
    obtain ⟨-, -, q3, q4, q5, -, -, -, -, q10⟩ := hQ'
    have := as_cpt p q4
    obtain ⟨a, b, hM⟩ := hSur π.ker g α β U π1.ker q hg hP hN.1 q10
    obtain ⟨k1, k2⟩ := hC hp Γ1 E1 π1 _ a b q3 q4 q5 ((hU p π.ker U hN.1).2 _ q q10).1 hM hc
    exact ⟨⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, hQ, k2⟩,
      fun h => (hH Γ E π g α β U EU Γ1 E1 π1 Q q _ a b hπ hg hP hN.1 hQ hM).2 h k1⟩
  have h3 : ∀ U : Subgroup π.ker, IsOpenNormalInExtension p π U → Lev p C π U := fun U hN => by
    obtain ⟨α, β, hP⟩ := h1
    obtain ⟨F1, _, _, _, _, _, _, q, hq⟩ := (hU p π.ker U hN.1).1
    obtain ⟨EU, ho, hm, -⟩ := exists_open_subgroup_extension_cyc_conj_inj hN hq.1 (nil F1) (nil U) fun b => b.elim0
    exact (key α β U EU hP hN ho hm).1
  refine ⟨h1, fun α β hP => (key α β ⊤ ⊤ hP ⟨isOpen_univ, fun _ _ _ => trivial⟩ isOpen_univ fun _ => Iff.rfl).2 rfl,
    h3, fun N hN => ?_⟩
  obtain ⟨U, u1, u2⟩ := exists_normal_le_of_isOpen N hN
  exact ⟨U, u1, u2, h3 U u2⟩

theorem profiniteLocalCriterion_of_theorem_of_converse (C : ExtensionCondition p) (h1 : P2 p C) (h2 : Conv p C) : ProfiniteLocalCriterion p C := by
  intro hp Γ E _ _ _ _ _ _ π g hΓ hπ hs hg
  refine ⟨fun ⟨α, β, a1, a2, a3⟩ => h1 hp Γ E π g α β hΓ hπ hs hg a1 a2 a3, fun h => ?_⟩
  obtain ⟨⟨α, β, a1⟩, a2, -, a3⟩ := h2 hp Γ E π g hΓ hπ hs hg h
  exact ⟨α, β, a1, a2 α β a1, a3⟩

theorem instances_of_converse (hT : CurveGroupType.TypeTheorem) (hX : CurveGroupType.Ex_Cut p) (hM : CurveGroupType.Mod_Cut p) (C : ExtensionCondition p) (h2 : Conv p C) :
    Inst p C := by
  intro hp
  refine (fun h => ⟨h, fun g hg => ?_⟩ : _ → _ ∧ _) fun Γ M _ _ _ _ _ a h1 h3 hg => ?_
  · obtain ⟨M, _, _, _, _, _, b, rfl, -⟩ := hM.2 g 0
    obtain ⟨Γ, a, a1, a2⟩ := hM.1 M 0 (nil _)
    obtain ⟨E, _, _, _, _, _, _, π, α, β, -, -, -, e1, e2, -, -, e3⟩ := h Γ M a a1 a2 hg
    exact ⟨Γ, E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, α, β, a1, e1, e2, e3⟩
  · obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, e1, e2, e3, e4⟩ :=
      hX Γ M 0 (nil _) ∅ a h1 ⟨fun c => c.elim0, fun V => by simp⟩ h3
    obtain ⟨_, _, _, _, _, _, _, -, -, -, ε, -, -, hε⟩ := exists_completeCurve_surfaceGroup_presentation p hT hX hM M
    have hW := e4 (nil _) ε hε fun c => c.elim0
    obtain ⟨⟨α, β, a1⟩, a2, -, a3⟩ := h2 hp Γ E π _ h1 e1 e2 hg ⟨M, _, _, _, _, _, nil _, ∅, ρ, a, ε, Φ, hW,
      CurveGroupType.SurfaceGroupStructure.as_perf fun γ => (e3.2.2 γ).1, fun _ γ => (e3.2.2 γ).1⟩
    exact ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, α, β, ρ, ε, Φ, e1, e2, e3, hW, a1,
      a2 α β a1, a3⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
