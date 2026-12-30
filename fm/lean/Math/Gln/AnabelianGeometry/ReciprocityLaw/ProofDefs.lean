import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words
import Gln.Results.Clauses.AbelianVarieties.Statements.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Topology Matrix Polynomial

variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]
  (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ])

def IsAbelian : Prop :=
  ∃ (r : ℕ) (P : Fin r → AbelianCuspForms.Pair K (PadicAlgCl ℓ)) (n d : Fin r → ℕ)
    (s : ∀ i, AbelianCuspForms.Rep K ℓ (n i)), (∀ i, AbelianCuspForms.Constituent (P i).A (P i).φ (d i) (s i)) ∧
    ∀ σ, (matrixOver ρ (PadicAlgCl ℓ) σ).charpoly = ∏ i, (s i σ).val.charpoly

def IsTateCoefficient : Prop :=
  ∃ (r : ℕ) (A : Fin r → AbelianCuspForms.AbelianVariety K) (T : ∀ i, AbelianCuspForms.Tate ℓ (A i))
    (B : ∀ i, Matrix (Fin (T i).N) (Fin (T i).N) (PadicAlgCl ℓ)), ∀ σ,
    (matrixOver ρ (PadicAlgCl ℓ) σ).trace = ∑ i, (B i * ((T i).ρ σ).val.map (algebraMap _ _)).trace

def FromCurves : Prop :=
  ∃ (C : ProPGrothendieck.FW.Fam (AlgebraicClosure K)) (w : ℕ) (b : (Fin w → ℚ_[ℓ]) →+ C.T)
    (B : Matrix (Fin w) (Fin w) (PadicAlgCl ℓ)), ProPGrothendieck.FW.Fam.Bs b ∧
    ∀ᶠ σ : GaloisGroup K in 𝓝 1, ∃ u M, C.Ga σ.toRingEquiv u ∧ ProPGrothendieck.FW.Fam.On b b u M ∧
      (matrixOver ρ (PadicAlgCl ℓ) σ).trace =
        (B * (LinearMap.toMatrix' M).map (algebraMap _ _)).trace

def PureAt (v : Place K) : Prop :=
  UnramifiedAt ρ v ∧ ∀ σ, IsFrobenius v σ → ∀ α ∈ (matrixOver ρ (PadicAlgCl ℓ) σ).charpoly.roots,
    IsIntegral ℤ α ∧ ∀ ι : PadicAlgCl ℓ →+* ℂ, ‖ι α‖ = √(v.asIdeal.absNorm : ℝ)

def placesOver (L : Type) [Field L] [NumberField L] [Algebra K L] (S : Set (Place K)) :
    Set (Place L) := {w | ∃ v ∈ S, w.asIdeal.LiesOver v.asIdeal}

namespace Extension

def Abelian (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (Y : X.Level) (V : Y.Layer ℓ), IsAbelian V.ρ

def Level.goodPlaces {X : Extension K} (Y : X.Level) : Set (Place Y.L) :=
  {w | ∃ P, IsWeilPolynomial w.asIdeal.absNorm P ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : Y.Layer ℓ), (ℓ : 𝓞 Y.L) ∉ w.asIdeal →
      UnramifiedAt V.ρ w ∧ FrobeniusPolynomial V.ρ w P}

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
