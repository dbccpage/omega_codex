import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable (p : ℕ) [Fact p.Prime]

theorem charP_ratFuncZModClosure₂ : CharP (RatFuncZModClosure p) p :=
  charP_algClosure_of_algebra (ka := ZMod p) (K := RatFunc (ZMod p)) p

theorem mem_constants_of_isIntegral_zmod {r : RatFuncZModClosure p} (hr : IsIntegral (ZMod p) r) :
    r ∈ kSet (K := RatFunc (ZMod p)) p := by
  classical
  let F := IntermediateField.adjoin (ZMod p) ({r} : Set (RatFuncZModClosure p))
  haveI : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hr
  haveI : Finite F := Module.finite_of_finite (ZMod p)
  letI : Fintype F := Fintype.ofFinite F
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  have hx := FiniteField.pow_card (⟨r, IntermediateField.mem_adjoin_simple_self _ r⟩ : F)
  rw [hn] at hx
  refine ⟨n, n.pos, ?_⟩
  have := congrArg Subtype.val hx
  simpa using this

end HE
end G
end PadicSections
