import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Frobenius.Defs
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayGroups

noncomputable section

open NumberField ClassFieldTheory AlgebraicNumberTheory

namespace Science.RayClassFields

variable {K : Type} [Field K] [NumberField K]

structure IsRayClassField (m : Ideal (𝓞 K)) (H : Type) [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H] : Prop where
  unramified : UnramifiedOutside H m
  ker : (artinMap H).ker ⊓ coprimeIdeals m = rayIdeals m

def artinSymbol (H : Type) [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (I : Ideal (𝓞 K)) : Gal(H/K) :=
  artinMap H (ofIdeal I)

variable {H : Type} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]

theorem artinSymbol_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    artinSymbol H (I * J) = artinSymbol H I * artinSymbol H J := by
  rw [artinSymbol, ofIdeal_mul hI hJ, map_mul]
  rfl

open scoped Classical in
def idealCharacter (m : Ideal (𝓞 K)) (χ : Gal(H/K) →* ℂˣ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I ≠ ⊥ ∧ IsCoprime I m then (χ (artinSymbol H I) : ℂ) else 0
  map_zero' := if_neg fun h => h.1 rfl
  map_one' := by
    rw [if_pos ⟨one_ne_zero, isCoprime_one_left⟩, artinSymbol, ofIdeal_one, map_one, map_one,
      Units.val_one]
  map_mul' I J := by
    by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
    · by_cases hJ : J ≠ ⊥ ∧ IsCoprime J m
      · rw [if_pos hI, if_pos hJ, if_pos ⟨mul_ne_zero hI.1 hJ.1, hI.2.mul_left hJ.2⟩,
          artinSymbol_mul hI.1 hJ.1, map_mul, Units.val_mul]
      · rw [if_neg hJ, mul_zero, if_neg fun h =>
          hJ ⟨right_ne_zero_of_mul h.1, h.2.of_mul_left_right⟩]
    · rw [if_neg hI, zero_mul, if_neg fun h => hI ⟨left_ne_zero_of_mul h.1, h.2.of_mul_left_left⟩]

def IsEvenAt {K H : Type} [Field K] [Field H] [Algebra K H] (χ : Gal(H/K) →* ℂˣ) (v : InfinitePlace K) : Prop :=
  ∀ (w : H →+* ℂ) (c : Gal(H/K)), InfinitePlace.mk (w.comp (algebraMap K H)) = v →
    ComplexEmbedding.IsConj w c → χ c = 1

end Science.RayClassFields
