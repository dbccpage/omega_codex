import Mathlib
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Polynomial
open NumberField.InfinitePlace.Completion
noncomputable section
namespace HilbertGaloisRepresentation
variable {F : Type} [Field F] [NumberField F]

structure IsSmoothWeightTwoAt (φ : GT.G F → ℂ) (w : InfinitePlace F) (hw : w.IsReal) : Prop where
  smooth : GT.SmoothAt (GT.jInf w (ringEquivRealOfIsReal hw)) φ
  weight : ∀ (θ : ℝ) g, φ (g * GT.jInf w (ringEquivRealOfIsReal hw) (GT.ex !![0, 1; -1, 0] θ)) =
    Complex.exp (2 * θ * Complex.I) * φ g
  casimir : ∀ g, GT.casimir (GT.lie (GT.jInf w (ringEquivRealOfIsReal hw))) φ g = 0
  scalar : ∀ (t : ℝˣ) g, φ (g * GT.jInf w (ringEquivRealOfIsReal hw) (GT.diag t t)) = φ g

def rep {Γ K : Type} [Group Γ] [Field K] (r : Γ →* GL (Fin 2) K) : Representation K Γ (Fin 2 → K) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] _).toMonoidHom.comp ((Units.coeHom _).comp r)

def Unramified {K : Type} [Field K] (r : Gal(AlgebraicClosure F/F) →* GL (Fin 2) K)
    (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime → P.LiesOver v.asIdeal →
    ∀ σ : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) → r σ = 1

def Main : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : GT.G F → ℂ)
  (l : ℕ) [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ),
  GT.IsCusp φ → (∀ (w : InfinitePlace F) (hw : w.IsReal), IsSmoothWeightTwoAt φ w hw) →
  ∃ r : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl l),
    Continuous r ∧ (rep r).IsSemisimpleRepresentation ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (a s : ℂ),
      (l : 𝓞 F) ∉ v.asIdeal → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
      (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
        φ (g * GT.jFin v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) →
      (∀ g, GT.heckeT v ϖ φ g = a * φ g) → (∀ g, φ (g * GT.jFin v (GT.diag ϖ ϖ)) = s * φ g) →
      Unramified r v ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v,
        (r Φ.σ).val.charpoly.map (ι : PadicAlgCl l →+* ℂ) =
          X ^ 2 - C a * X + C ((Ideal.absNorm v.asIdeal : ℂ) * s)
end HilbertGaloisRepresentation
