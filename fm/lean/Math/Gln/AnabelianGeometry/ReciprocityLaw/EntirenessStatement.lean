import Gln.AnabelianGeometry.ReciprocityLaw.Curves
import Gln.AnabelianGeometry.ReciprocityLaw.EulerProducts
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField

section representations
variable {L : Type} [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]
  (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]) (ι : PadicAlgCl ℓ ≃+* ℂ)

structure SerreFactors where
  r : ℕ
  n : Fin r → ℕ
  R : ∀ i, GaloisGroup L →* GL (Fin (n i)) (PadicAlgCl ℓ)
  irreducible : ∀ i, ArithmeticGeometry.IsIrreducible (R i)
  charpoly : ∀ σ, (matrixOver ρ (PadicAlgCl ℓ) σ).charpoly = ∏ i, (R i σ⁻¹).val.charpoly
  w : Fin r → ℤ
  D : Fin r → ArithmeticGeometry.Field.Factors L
  factors : ∀ i, ArithmeticGeometry.Field.IsSerreFactors ι (R i) (D i) (w i)

variable {ρ ι} in
def SerreFactors.IsEntire (F : SerreFactors ρ ι) : Prop :=
  ∃ (Λ : ℂ → ℂ) (c : ℝ), Differentiable ℂ Λ ∧ ∀ s : ℂ, c < s.re → ∃ z : ℂ,
    HasProd (fun v : Place L => ∏ i, ((F.D i).linv v s)⁻¹) z ∧
      Λ s = (∏ i, (F.D i).gamma (F.w i) s) * z

def HasEntireLFunction : Prop := ∃ F : SerreFactors ρ ι, F.IsEntire

def SatisfiesHasseWeil : Prop :=
  ∃ F : SerreFactors ρ ι, F.IsEntire ∧
    ∀ i, F.w i = 1 ∧ ∃ C η Λ, ArithmeticGeometry.Field.IsCompleted (F.D i) 1 0 C η Λ

end representations

namespace Extension
variable {K : Type} [Field K] [NumberField K] (X : Extension K)

def HasEntireLayers : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (ι : PadicAlgCl p ≃+* ℂ), X.IsAdmissible p ∧
    ∀ (Y : X.Level) (V : Y.Layer p), HasEntireLFunction V.ρ ι

structure Entireness : Prop where
  criterion : X.IsCurve ↔ X.HasEntireLayers
  equivalent : ∀ (p : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ), X.IsAdmissible p →
    [X.IsCurve, ∀ (Y : X.Level) (V : Y.Layer p), HasEntireLFunction V.ρ ι,
      ∀ (Y : X.Level) (V : Y.Layer p), HasEntirePartialLFunction V.ρ ι,
      ∀ (Y : X.Level) (V : Y.Layer p), HasNoPoleAtTwo V.ρ ι].TFAE
  hasseWeil : X.IsCurve → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (Y : X.Level)
    (V : Y.Layer ℓ), SatisfiesHasseWeil V.ρ ι

end Extension

def EntirenessCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Entireness

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
