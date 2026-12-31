import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows

set_option autoImplicit false

open scoped MatrixGroups Topology UpperHalfPlane
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

variable {g : ℕ}

def curvePeriod (A : Mat ℚ g) (τ : ℂ) : Mat ℂ g := τ • (Aᵀ * A).map ((↑) : ℚ → ℂ)

def curveBasis (A : Mat ℚ g) : Mx g ℚ := AH.blk A 0 0 A⁻¹ᵀ

def curveAction {F : Type} [Field F] (A : Mat ℚ g) (m : SL(2, F)) : Mx g F :=
  (curveBasis A)⁻¹.map ((↑) : ℚ → F) * kr g (m⁻¹).1ᵀ * (curveBasis A).map ((↑) : ℚ → F)

structure IsLevel (A : Mat ℚ g) (N : ℕ) : Prop where
  ne_zero : N ≠ 0
  form : ∀ (R : Subring ℂ) (M : ℕ), IsCoefficientRing R → M ≠ 0 → (N : ℂ)⁻¹ ∈ R → (M : ℂ)⁻¹ ∈ R →
    ∀ β β' m m', IsFormOver R g fun τ : ℍ =>
      X0 (curvePeriod A τ) β (rr M m) * X0 (curvePeriod A τ) β' (rr M m')
  transform : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∃ U : Mx g ℤ,
    zq U = curveAction A (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ) ∧
    ∀ τ : ℍ, ∃ κ ≠ (0 : ℂ), ∀ β x,
      X0 (curvePeriod A ↑(γ • τ)) β (qr (zq U) *ᵥ x) = κ * X0 (curvePeriod A τ) β x

def LevelStep : Prop := ∀ g (A : Mat ℚ g), A.det ≠ 0 → ∃ N, IsLevel A N

def CurveStep : Prop := AllB fun {_ n g} Φ Z _ _ => ∃ (A : Mat ℚ g) (v : Fin n → ℂ),
  A.det ≠ 0 ∧ Z v = curvePeriod A 1 ∧ Complex.I • v ∈ Φ.T ∧
    ∀ χ : SL(2, ℚ), ((toReal χ • UpperHalfPlane.I : ℍ) : ℂ) • v ∈ Φ.T →
      Alg Φ (((toReal χ • UpperHalfPlane.I : ℍ) : ℂ) • v)

def TransportStep : Prop := AllB fun {_ n g} Φ Z l _ => ∀ (A : Mat ℚ g) (v : Fin n → ℂ) (N q : ℕ)
  [Fact q.Prime] (io : ℂ ≃+* ℂ_[q]), 0 < g → A.det ≠ 0 → Z v = curvePeriod A 1 → IsLevel A N → ¬q ∣ N →
  IsSupersingularPlace io.toRingHom → Alg Φ (Complex.I • v) → Φ.Good io.toRingHom (Complex.I • v) →
  ∃ B : SL(2, ℂ_[q]), ∀ᶠ M in 𝓝 1, ∀ u : SL(2, ℚ_[l]), IsSymmetry io.toRingHom u M →
    ∃ (χ : SL(2, ℚ)) (y : Fin n → ℂ) (γ : Mx g ℤ_[l]) (o : Mat ℂ_[q] g),
      y = ((toReal χ • UpperHalfPlane.I : ℍ) : ℂ) • v ∧ Φ.Good io.toRingHom y ∧
      Tr Φ io.toRingHom y (Complex.I • v) γ ∧
      ql γ * (curveAction A χ).map ((↑) : ℚ → ℚ_[l]) = curveAction A u ∧ o.det ≠ 0 ∧
      Jm Φ io.toRingHom y (io ∘ Φ.y (Complex.I • v)) * (Φ.per y).map io *
          (curveAction A χ * (curveBasis A)⁻¹).map ((↑) : ℚ → ℂ_[q]) =
        (Φ.per (Complex.I • v)).map io * curveAction A (B * M * B⁻¹) *
          (curveBasis A)⁻¹.map ((↑) : ℚ → ℂ_[q]) * AH.blk o 0 0 o

def SpanStep : Prop :=
  PlaceStep → SymmetryStep → DensityStep → LevelStep → CurveStep → TransportStep → DenStmt

end MainClauses.AnabelianReciprocity.ProP.Seeds
