import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.TwistedHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertSemigroup
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.HeckeInvolutiveTwist
open UnitaryBaseChange.InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}

theorem trOn_bot {Y : Type} [AddCommGroup Y] [Module ℂ Y] (f : Module.End ℂ Y) : trOn ⊥ f = 0 := by
  unfold trOn; split_ifs
  · rw [Subsingleton.elim (f.restrict _) 0, map_zero]
  · rfl

theorem J_star (L : FrameLevel₂ Z) {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J) : (star j)⁻¹ ∈ L.J := by
  refine inv_mem ?_
  simp only [FrameLevel₂.J, Subgroup.mem_iInf, Subgroup.mem_comap] at hj ⊢
  intro w
  have := L.st (cP w) j (hj (cP w))
  rwa [AdelicMatching.cPP] at this

theorem gen_eq {G : Type} [Group G] (ρ : Rp G) (J : Subgroup G) (S : Subsemigroup (FiniteAdelicUnits₃ E 𝔅)) (t : FiniteAdelicUnits₃ E 𝔅 → G)
    (χ : FiniteAdelicUnits₃ E 𝔅 → ℂ) : gen ρ J (S : Set (FiniteAdelicUnits₃ E 𝔅)) t χ =
      BlockTraceLinearAlgebra.genEigenvectorSpan (fx ρ J) (fun k : S => hk ρ J (t k.1)) (fun k => χ k.1) := by
  unfold gen BlockTraceLinearAlgebra.genEigenvectorSpan
  congr 1
  ext y
  exact and_congr_right fun _ => ⟨fun h k => h k.1 k.2, fun h x hx => h ⟨x, hx⟩⟩

end UnitaryBaseChange.HeckeInvolutiveTwist
