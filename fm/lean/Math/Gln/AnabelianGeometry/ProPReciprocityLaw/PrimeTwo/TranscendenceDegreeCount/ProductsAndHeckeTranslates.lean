import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Products
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Transport
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix ProP.Family ProP.Family.Varieties ProP.Count
open ProP.Index (moduli)

variable {g : ℕ} (ι : ℂ ≃+* ℂ_[2])

structure IsGoodVariety (Ω : Mat g ℂ) : Prop where
  isPeriodMatrix : IsPeriodMatrix Ω
  isAlgebraic : ∀ c ∈ moduli Ω, IsAlgebraic ℚ_[2] (ι c)
  good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω

structure ProductFacts : Prop where
  transport : ∀ {a b ε} {A A' : Mat a ℂ} {B B' : Mat b ℂ}, 0 < ε → IsPeriodMatrix A → IsPeriodMatrix B →
    ∀ (x : Transport ι ε A A') (y : Transport ι ε B B'), ∃ z : Transport ι ε (prod A B) (prod A' B'),
      z.deRham = prodMatrix x.deRham y.deRham ∧ ∀ N, z.label N = prodMatrix (x.label N) (y.label N)
  frame : ∀ {a b} {A : Mat a ℂ} {B : Mat b ℂ} {F F'}, IsPeriodMatrix A → IsPeriodMatrix B →
    IsDeRhamFrame A F → IsDeRhamFrame B F' → IsDeRhamFrame (prod A B) (prodMatrix F F')
  good : ∀ {a b} {A : Mat a ℂ} {B : Mat b ℂ}, IsPeriodMatrix A → IsPeriodMatrix B →
    GoodReduction (ι : ℂ →+* ℂ_[2]) A → GoodReduction (ι : ℂ →+* ℂ_[2]) B →
    GoodReduction (ι : ℂ →+* ℂ_[2]) (prod A B)

def HeckeTranslatesByRotationsExist (l : ℕ) [Fact l.Prime]
    (IsCrystalline : ∀ {g}, (ℂ ≃+* ℂ) → Mat g ℂ → Mat g ℂ → Mat (g + g) ℂ → Prop) : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Mat g ℂ) (τ : ℂ ≃+* ℂ) (t : Mat (g + g) ℤ_[l]), 0 < g → IsGoodVariety ι Ω →
    IsPeriodMatrix Ω' → IsInertial ι τ → IsConjugate τ Ω Ω' → IsTateMatrix τ Ω Ω' t → ∀ ε > (0 : ℝ),
    ∃ (Y : _) (y : Transport ι ε (prod Ω Ω') Y) (ψ : _) (c s : ℤ) (A B : Mat (g + g) ℂ),
      IsHom Ω Y ψ ∧ c ≠ 0 ∧ s ≠ 0 ∧
      ψ.map (Int.cast : ℤ → ℤ_[l]) = y.tate l * (c • (product Ω Ω').inl.map (Int.cast : ℤ → ℤ_[l]) +
        s • ((product Ω Ω').inr.map (Int.cast : ℤ → ℤ_[l]) * t)) ∧
      ψ.map (Int.cast : ℤ → ℂ) = y.deRham * s • ((product Ω Ω').inl.map (Int.cast : ℤ → ℂ) * A +
        (product Ω Ω').inr.map (Int.cast : ℤ → ℂ) * B) ∧ IsCrystalline τ Ω Ω' B ∧
      ∀ φ φ', IsHom Ω Ω φ → IsHom Ω' Ω' φ' →
        t * φ.map (Int.cast : ℤ → ℤ_[l]) = φ'.map (Int.cast : ℤ → ℤ_[l]) * t →
        Commute A (φ.map (Int.cast : ℤ → ℂ)) ∧ B * φ.map (Int.cast : ℤ → ℂ) = φ'.map (Int.cast : ℤ → ℂ) * B

end MainClauses.AnabelianReciprocity.ProP.Two
