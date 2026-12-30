import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatements

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def TameKummerElementOfPrime (r : ℕ) : Prop := r.Prime → TameKummerElementOfFunctionField p ka E A r

def InertiaKummerActionOnRootsOfPrime (r : ℕ) : Prop := r.Prime → InertiaKummerActionOnUniformizerRoots p ka E A r

def ProPartKeepsRootActionOfPrime (r : ℕ) : Prop := r.Prime → ProPartKeepsRootAction p ka E A r

theorem tau_of_parts2 (r : ℕ) (hU : ClosurePlaceHasUniformizer p ka E A)
    (hK : InertiaKummerActionOnRootsOfPrime p ka E A r) (hR : ProPartKeepsRootActionOfPrime p ka E A r) :
    TameKummerElementOfPrime p ka E A r := fun hr =>
  tau_of_parts p ka E A r hU (hK hr) (hR hr)

theorem of_parts3 (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) [Fact r.Prime] (hrp : r ≠ p)
    (hT : TameKummerElementOfPrime p ka E A r) (hY : ProInertiaConjugacyOfFunctionField p ka E A r) : TameGeneratorAndFrattiniForm p E A r :=
  of_parts2 p ka E A hS r hrp (hT Fact.out) hY

end G
end PadicSections
