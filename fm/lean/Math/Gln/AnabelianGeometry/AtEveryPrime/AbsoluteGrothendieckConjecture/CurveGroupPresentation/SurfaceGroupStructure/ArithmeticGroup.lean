import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.ArithmeticGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedLine.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_instP_atEveryPrime (hT : TypeTheorem) (hX : Ex_Cut p) (hM : BranchCycleArgument p) (hQ : PuncturedLineGroup.CurveQuotientField p) (hC : PuncturedLineGroup.LocalTheoremConverseAtEveryPrime p) :
    PadicInstanceOfLocalHypothesesAtEveryPrime p := by
  intro hp Γ M _ _ _ _ _ n b S a h1 h2 h3 h4 h5
  obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, e1, e2, e3, e4⟩ := hX Γ M n b S a h1 h2 h3
  have := TowerChain.as_cpt p e1
  obtain ⟨α, β, x, ε, t1, -, t3, t4⟩ := hT (Qb p) M π.ker n b S ρ (as_card p) h2 e3
  have hW := e4 x ε t3 t4
  have hE : IsQuotE p π.ker.subtype π x _ True := ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW,
    as_perf fun γ => (e3.2.2 γ).1, fun _ γ => (e3.2.2 γ).1⟩
  have hm := hM Γ E π M _ n x b S ρ a ε Φ hW
  obtain ⟨KK, _, _, ac, hA⟩ := hQ Γ E π _ n x True e1 hE
  exact ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, α, β, x, ρ, ε, Φ, e1, e2, e3, hW, t1, hm,
    (hC hp Γ E π _ n α β x KK ac h1 e1 e2 h4 h5 t1 hm hA).2⟩

theorem existsGraphMovingExtension_of_padicInstance_atEveryPrime (hI : PadicInstanceOfLocalHypothesesAtEveryPrime p) (hM : Mod_Cut p) : ExistsMarkedExtensionInstanceAtEveryPrime p := by
  intro hp g n h1 h2
  classical
  obtain ⟨M, _, _, _, _, _, b, rfl, hb⟩ := hM.2 g n
  obtain ⟨Γ, a, a1, a2⟩ := hM.1 M n b
  obtain ⟨E, _, _, _, _, _, _, π, α, β, x, -, -, -, e1, e2, -, -, e3⟩ :=
    hI hp Γ M n b (Finset.univ.image b) a a1 ⟨hb, fun V => by simp⟩ a2 h1 h2
  exact ⟨Γ, E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, α, β, x, a1, e1, e2, e3⟩

end

end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
