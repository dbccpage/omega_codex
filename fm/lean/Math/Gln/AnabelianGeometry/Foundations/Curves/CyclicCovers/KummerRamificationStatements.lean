import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements

namespace PadicSections
namespace G

open B

def KummerTotallyRamifiedExists : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (n : ℕ) (f : F) (D : HDiv k F) (V : HPlace k F), (n : k) ≠ 0 → 1 ≤ n → IsDivOf k F f D →
      IsCoprime (D V) (n : ℤ) → ∀ C : KummerCover k F n f,
        ∃ W : HPlace k C.E, FunctionFieldPlaceLiesOver W V ∧ (∀ W' : HPlace k C.E, FunctionFieldPlaceLiesOver W' V → W' = W) ∧
          ∀ (t : F) (s : C.E), IsUnif V t → IsUnif W s →
            W.1.valuation (algebraMap F C.E t) = W.1.valuation s ^ n

def KummerUnramified : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (n : ℕ) (f : F) (D : HDiv k F) (V : HPlace k F), (n : k) ≠ 0 → 1 ≤ n → IsDivOf k F f D →
      (n : ℤ) ∣ D V → ∀ C : KummerCover k F n f, ∀ W : HPlace k C.E, FunctionFieldPlaceLiesOver W V →
        ∀ t : F, IsUnif V t → IsUnif W (algebraMap F C.E t)

end G
end PadicSections
