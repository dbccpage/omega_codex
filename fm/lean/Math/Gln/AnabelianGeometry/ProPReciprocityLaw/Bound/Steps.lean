import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximation
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Tower

set_option autoImplicit false

open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

namespace MainClauses.AnabelianReciprocity.ProP.Bound

def ApproximationSpecializes : Prop :=
  ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l →
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p])
      (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) (A : Approximation x),
      z ∈ Φ.T → Φ.fld z ≤ K → Φ.Good io z → Φ.Near io z x →
      ∀ᶠ j in A.filter, ∀ f ∈ RegK Φ K,
        Φ.val io z x (MumfordTateTateForms.LG.ext Φ f) = 0 → Φ.val io z (A.point j) (MumfordTateTateForms.LG.ext Φ f) = 0

def PeriodBound : Prop :=
  ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → 0 < g →
    ∀ (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p])
      (A : Approximation x) (d Θ : ℕ), Φ.Good io z → Φ.Near io z x →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d →
      ∃ C : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (δ ρ : ℕ) (e : TensorCoordinates₂ g δ ℤ)
        (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x)))
        (q : TensorCoordinates₂ g δ ℤ_[l] →ₗ[ℤ_[l]] Fin ρ → ℤ_[l]),
        MumfordTateTateForms.ee (1 / (16 * l)) ∈ K → (∀ i, x i ∈ closure (io '' K)) → Φ.Seeded l K z e →
        (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p]
          ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x)))) →
        (∀ᶠ j in A.filter, ∃ c : ℕ, l ^ c ≤ A.scale j ^ (Θ * (δ + 1)) ∧ ∀ v : Fin ρ → ℤ_[l],
          (l : ℤ_[l]) ^ c • v ∈ Submodule.span ℤ_[l]
            ((fun γ : Mx g ℤ_[l] => q (act γ e)) '' Φ.Gal io K z (A.point j))) →
        ρ ≤ C * (δ + 1) ^ d * Module.finrank (Φ.Kx io K z x) U

end MainClauses.AnabelianReciprocity.ProP.Bound
