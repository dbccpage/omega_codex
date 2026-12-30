import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.EquivarianceLemma
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.EvaluationMap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldCharacters.Main

namespace PadicSections
namespace G

open HE

theorem isMultiplicativeKummerCharacter_smul (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) :
    ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → ∀ s : GK K,
      ∀ f : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f →
        s • be ∈ LevelCompositumField l D m b ∧ s • be ≠ 0 ∧
          IsFiniteOrderGaloisCharacter p l D io m b (s • be) (fun g => s (f (s⁻¹ * g * s))) := by
  intro io hio m b _ be hbe h0 s f hf
  have : CharP (Cl K) p := charP_algClosure_of_algebra₂ (K := K) p ka
  have : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  exact eqv_aux hp hl hpl hR io hio hbe h0 s f hf

end G
end PadicSections
