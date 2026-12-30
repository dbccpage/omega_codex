import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Lattice
set_option autoImplicit false
open scoped Classical NumberField Matrix
open Polynomial Filter IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
noncomputable section
namespace ArtinGalois.FrobeniusProjector

def ProjectorPolynomialInFrobenius : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  InertiaProjectorFormConjugate U V π ρ → RedAt U ρ → ∀ i : U.Δ.d11.gs, ∃ Q : A[X],
    aeval (ρ fun n => (U.Q n).φ i).val Q * aeval (ρ fun n => (U.Q n).φ i).val Q = aeval (ρ fun n => (U.Q n).φ i).val Q ∧
    (ρ fun n => (U.Q n).τ i).val = 1 + (π ((GermOf U V).δ i) - 1) • aeval (ρ fun n => (U.Q n).φ i).val Q ∧
    ∃ E₁ : Matrix (Fin U.B.p) (Fin U.B.p) (OE U.S.E),
      (∀ a b, aeval (ρ fun n => (U.Q n).φ i).val Q a b - algebraMap U.S.E A ⟨(E₁ a b : Ql U.B.p), (E₁ a b).2.1⟩ ∈
        maximalIdeal A) ∧ Cong (maximalIdeal (OE U.S.E)) E₁ (eb U.B.p (OE U.S.E))

def ProjAsm : Prop := ProjectorPolynomialInFrobenius → ArtinGalois.JetResidueLattice.Proj

end ArtinGalois.FrobeniusProjector
