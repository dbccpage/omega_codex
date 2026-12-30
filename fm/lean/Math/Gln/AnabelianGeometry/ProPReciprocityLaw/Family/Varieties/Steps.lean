import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix MumfordTateTateForms.LG ProP.Count

def EndomorphismsSpecialise : Prop := LevelRing.AllB fun {_ n g} Φ _ l _ =>
  ∀ w ∈ Φ.T, ∀ φ, LevelRing.Hom Φ w w φ → ∃ F : Finset ℂ, ∀ (R : Subring ℂ) (ψ : R →+* ℂ), ∀ s ∈ Φ.T,
    (∀ c ∈ F, c ∈ R) → (∀ q : ℚ, (q : ℂ) ∈ R) → (∀ G ∈ Φ.Reg, ∃ h : G w ∈ R, ψ ⟨_, h⟩ = G s) →
    ∃ φ', LevelRing.Hom Φ s s φ' ∧ (∀ i j, ∃ h : LevelRing.dRm Φ w φ i j ∈ R, ψ ⟨_, h⟩ = LevelRing.dRm Φ s φ' i j) ∧
      ∀ (t : Fn n → ℂ) (γ : Mx g ℤ_[l]), (∀ a m, ∃ i, t (Φ.Y (l ^ a) m i) ≠ 0) →
        (∀ a m i, ∃ h : Φ.Y (l ^ a) m i w ∈ R, ψ ⟨_, h⟩ = t (Φ.Y (l ^ a) m i)) → Φ.Sends t (· s) γ →
        φ'.map (Int.cast : ℤ → ℤ_[l]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[l])

def DeRhamIsAlgebraic : Prop := LevelRing.AllB fun Φ _ _ _ =>
  ∀ w ∈ Φ.T, ∀ φ, LevelRing.Hom Φ w w φ → ∀ i j, LevelRing.dRm Φ w φ i j ∈ algebraicOver (Set.range (Φ.y w))

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

def CentreExists : Prop := LevelRing.AllB fun {_ _ g} Φ _ l _ =>
  ∀ w ∈ Φ.T, Φ.Good ι.toRingHom w → ∃ (s : _) (γ : Mx g ℤ_[l]), LevelRing.Alg Φ s ∧ LevelRing.Tr Φ ι.toRingHom s w γ ∧
    ∀ φ, LevelRing.Hom Φ w w φ → ∃ φ', LevelRing.Hom Φ s s φ' ∧
      γ * φ'.map (Int.cast : ℤ → ℤ_[l]) = φ.map (Int.cast : ℤ → ℤ_[l]) * γ ∧
      LevelRing.Jm Φ ι.toRingHom s (ι ∘ Φ.y w) * (LevelRing.dRm Φ s φ').map ι =
        (LevelRing.dRm Φ w φ).map ι * LevelRing.Jm Φ ι.toRingHom s (ι ∘ Φ.y w)

def TransportsAreFrames : Prop :=
  ∀ K₀ n g (Φ : Raw K₀ n g) r z Z (τ : ℂ ≃+* ℂ) (e : ℕ) (w : ℕ → Fin n → ℂ) (S : Set ℂ),
    Comparison.IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r z Z → (∃ C, Φ.Slow (ι : ℂ →+* ℂ_[p]) C z) →
    (∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z z) β / null (Z z) β'))) → IsInertial ι τ →
    (∀ i ≤ e, InDisc Φ (ι : ℂ →+* ℂ_[p]) z (w i) ∧ IsConjugate (τ ^ i) (Z z) (Z (w i))) →
    (∀ i ≤ e, IsVarietyOver S (Z (w i))) →
    AreFrames S (Z z) τ e fun i => Comparison.frame Φ ι z z (w i)

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
