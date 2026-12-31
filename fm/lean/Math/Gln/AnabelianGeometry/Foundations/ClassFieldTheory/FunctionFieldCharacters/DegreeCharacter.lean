import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.LargeBaseField
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ExtensionToClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.FrobeniusExistence
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Tau
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.IdeleDivisors
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PrincipalDivisorValues
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ClassOfPointDifference

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace IdeleDegreeCharacter

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_isFrobeniusOverPlace [Finite ka] (hK : B.IsFunField ka K) (x : B.HPlace ka K) : ∃ g, IsFrobeniusOverPlace x g := by
  obtain ⟨w, hw⟩ := liftEx_holds K x.1
  have hwt : w ≠ ⊤ := ne_top_of_below_ne_top w (by rw [hw]; exact x.2.2)
  obtain ⟨g, hg⟩ := frobEx_holds ka K hK w hwt
  exact ⟨g, w, hw, hg⟩

theorem uniformizerIdele_nsmul (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) (n : ℕ) :
    piE pi ((n : ℤ) • E) = piE pi E ^ n := by
  apply Subtype.ext; funext v
  rw [SubgroupClass.coe_pow, Pi.pow_apply, piE_apply₃, piE_apply₃, Finsupp.smul_apply,
    smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem char_uniformizerIdele_eq_pow_deg {k : Type} [Field k] (χ : Ide ka K →* kˣ) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (h0 : ∀ u D, IsIdDiv u D → D.deg = 0 → χ u = 1)
    (y0 : B.HPlace ka K) (hy0 : y0.deg = 1) (y : B.HPlace ka K) :
    χ (piE pi (Finsupp.single y 1)) = χ (piE pi (Finsupp.single y0 1)) ^ y.deg := by
  set D : B.HDiv ka K := Finsupp.single y 1 - ((y.deg : ℕ) : ℤ) • Finsupp.single y0 1 with hD
  have hD0 : D.deg = 0 := by
    change B.degHom ka K D = 0
    rw [hD, map_sub, map_zsmul, B.TranslateDifferenceClass.deg_single, B.TranslateDifferenceClass.deg_single, hy0, smul_eq_mul]
    push_cast; ring
  have h1 := h0 _ D (ideleDivisor₂_isPiE hpi D) hD0
  rw [hD, piE_sub, uniformizerIdele_nsmul, map_mul, map_inv, map_pow, mul_inv_eq_one] at h1
  exact h1

end IdeleDegreeCharacter
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
