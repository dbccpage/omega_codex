import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FrattiniArgument

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def TameKummerElementOfFunctionField (r : ℕ) : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → TameInertiaKummerElementExists E A r

def ProInertiaConjugacyOfFunctionField (r : ℕ) [Fact r.Prime] : Prop :=
  IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ProInertiaConjugateToPower p E A r

theorem of_parts2 (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) [Fact r.Prime] (hrp : r ≠ p)
    (hT : TameKummerElementOfFunctionField p ka E A r) (hY : ProInertiaConjugacyOfFunctionField p ka E A r) : TameGeneratorAndFrattiniForm p E A r :=
  tameInertiaGenerator_of_kummer_of_conjugate hS r hrp (hT hS hrp) (hY hS hrp)

end G
end PadicSections
