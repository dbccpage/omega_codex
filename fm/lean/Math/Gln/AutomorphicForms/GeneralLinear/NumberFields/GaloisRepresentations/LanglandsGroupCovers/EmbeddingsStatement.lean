import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupCovers.Statement

open NumberField RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory

namespace GeneralLinearForms.Langlands.Cover
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Twisted LocalLanglandsTheory

def CoversHaveRealPlace : Prop := ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Equipped L → IsAbsolute N → ∃ ι : RealWeilGroup →ₜ* Z, FiniteCoverTheory.IsInfinite N ι ∧ Carries N ι

def Good : Prop := ∀ (L : Lin) [World L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z) (D : LocalLanglandsTheory.Datum) (f : D.Z ≃ₜ* Z) (K : Type) [Field K] [NumberField K] (Λ : Labels N K) (n : ℕ)
  (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ) i ε (φ : FormsOfAllRanks.Statement.Eigenform n K), 1 ≤ n → Restricts D f ρ i ε (FormsAsCovers.Statement.params φ) →
    ∃ Y : RealIsobaricSum K, Y.r = 1 ∧ D.Attached ε (dual D f ρ) Y ∧ ∀ v ∉ φ.S, Y.HasIsobaricSatakeParameters v (FormsAsCovers.Statement.params φ v) ∧ D.Unr ε (dual D f ρ) v (FormsAsCovers.Statement.params φ v)

def CoverGroupIdentification : Prop := OneGroup ∧ CoversHaveRealPlace ∧ Good

end GeneralLinearForms.Langlands.Cover
