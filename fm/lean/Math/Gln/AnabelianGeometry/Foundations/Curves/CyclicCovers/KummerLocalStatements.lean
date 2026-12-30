import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B

def FunctionFieldPlaceLiesOver {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E]
    [Algebra F E] (W : HPlace k E) (V : HPlace k F) : Prop :=
  W.1.comap (algebraMap F E) = V.1

def KummerCoverDegree : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (n : ℕ) (f : F) (D : HDiv k F) (V : HPlace k F), (n : k) ≠ 0 → 1 ≤ n → IsDivOf k F f D →
      IsCoprime (D V) (n : ℤ) → ∀ C : KummerCover k F n f,
        Module.finrank F C.E = n ∧ ∃ (ze : k) (ta : C.E ≃ₐ[F] C.E), IsPrimitiveRoot ze n ∧
          ta C.y = algebraMap k C.E ze * C.y

def KummerTotallyRamified : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (n : ℕ) (f : F) (D : HDiv k F) (V : HPlace k F), (n : k) ≠ 0 → 1 ≤ n → IsDivOf k F f D →
      IsCoprime (D V) (n : ℤ) → ∀ C : KummerCover k F n f,
        ∃! W : HPlace k C.E, FunctionFieldPlaceLiesOver W V ∧ ∀ (t : F) (s : C.E), IsUnif V t → IsUnif W s →
          W.1.valuation (algebraMap F C.E t) = W.1.valuation s ^ n

def KummerAveraging : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (n : ℕ) (f : F), (n : k) ≠ 0 → ∀ (C : KummerCover k F n f) (ze : k) (ta : C.E ≃ₐ[F] C.E),
      IsPrimitiveRoot ze n → ta C.y = algebraMap k C.E ze * C.y →
      ∀ D' : HDiv k C.E, (∀ W : HPlace k C.E, ∀ W' : HPlace k C.E,
          W'.1 = W.1.comap (ta : C.E →+* C.E) → D' W' = D' W) →
        ∀ g : Fin n → F, (∑ i, algebraMap F C.E (g i) * C.y ^ (i : ℕ)) ∈ LSp D' →
          ∀ i, algebraMap F C.E (g i) * C.y ^ (i : ℕ) ∈ LSp D'

end G
end PadicSections
