import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Steps
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two

open Matrix Complex ProP.Family
open ProP.Count (Mat algebraicOver firstKind IsVarietyOver)
open MumfordTateTateForms (tc)

variable {g : ℕ}

def complexTheta (Ω : Mat g ℂ) (x : Fin (g + g) → ℂ) : ℂ :=
  ∑' m : Fin g → ℤ,
    letI k : Fin g → ℂ := fun i => m i
    letI a : Fin g → ℂ := fun i => x (Fin.castAdd g i)
    letI b : Fin g → ℂ := fun i => x (Fin.natAdd g i)
    exp (Real.pi * I * ((k + a) ⬝ᵥ Ω *ᵥ (k + a) + ((2 : ℂ) • k + a) ⬝ᵥ b))

def complexWeyl (x : Fin (g + g) → ℂ) (F : (Fin (g + g) → ℂ) → ℂ) (u : Fin (g + g) → ℂ) : ℂ :=
  exp (Real.pi * I * (x ⬝ᵥ riemannForm ℂ g *ᵥ u)) * F (u + x)

def thetaGerm (Ω : Mat g ℂ) (N : ℕ) (m : Fin (g + g) → ℤ) (β : Quarter g) : (Fin (g + g) → ℂ) → ℂ :=
  complexWeyl (fun i => 8 * m i / N) (complexWeyl (fun i => (β i : ℕ) / 4) (complexTheta Ω))

def thetaJet (Ω : Mat g ℂ) (T : Mat (g + g) ℂ) (N : ℕ) (m : Fin (g + g) → ℤ) (β : Quarter g) :
    MvPowerSeries (Fin (g + g)) ℂ :=
  tc fun u => thetaGerm Ω N m β (T *ᵥ u)

variable (ι : ℂ ≃+* ℂ_[2])

def HasTaylorSum (F : ℂ → ℂ) (v : ℂ) : Prop :=
  HasSum (fun j => ι (iteratedDeriv j F 0 / j.factorial)) (ι v)

structure Transport (ε : ℝ) (Ω Ω' : Mat g ℂ) where
  step : Mat g ℂ
  deRham : Mat (g + g) ℂ
  label : ℕ → Mat (g + g) ℤ
  scalar : ℂ
  isPeriodMatrix : IsPeriodMatrix Ω'
  isSymm : step.IsSymm
  small : ∀ i j, ‖ι (step i j)‖ ≤ ε
  symplectic : deRhamᵀ * riemannForm ℂ g * deRham = riemannForm ℂ g
  jets : ∀ N, Odd N → ∀ m β d, HasTaylorSum ι (fun t => (thetaJet (Ω + t • step) 1 N m β).coeff d)
    (scalar * (thetaJet Ω' deRham N (label N *ᵥ m) β).coeff d)

namespace Transport

variable {ι} {ε ε' : ℝ} {Ω Ω' : Mat g ℂ} (t : Transport ι ε Ω Ω')

def mono (h : ε ≤ ε') : Transport ι ε' Ω Ω' := { t with small := fun i j => (t.small i j).trans h }

open Classical in
def tate (l : ℕ) [Fact l.Prime] : Mat (g + g) ℤ_[l] :=
  if h : ∃ γ : Mat (g + g) ℤ_[l], ∀ a, γ.map (PadicInt.toZModPow a) = (t.label (l ^ a)).map Int.cast
  then h.choose else 1

structure IsRegular : Prop where
  scalar_ne_zero : t.scalar ≠ 0
  filtration : ∃ A : Mat g ℂ, IsUnit A ∧ periods Ω' * t.deRham = A * periods (Ω + t.step)
  label_symplectic : ∀ N, Odd N →
    ((t.label N)ᵀ * riemannForm ℤ g * t.label N).map Int.cast = riemannForm (ZMod N) g
  label_of_dvd : ∀ N M, Odd M → N ∣ M → (t.label M).map (Int.cast : ℤ → ZMod N) = (t.label N).map Int.cast
  map_tate_of_ne_two : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ a,
    (t.tate l).map (PadicInt.toZModPow a) = (t.label (l ^ a)).map Int.cast
  unique : ∀ t' : Transport ι ε Ω Ω', t'.step = t.step ∧ t'.deRham = t.deRham ∧ t'.scalar = t.scalar ∧
    ∀ N, Odd N → (t'.label N).map (Int.cast : ℤ → ZMod N) = (t.label N).map Int.cast

end Transport

def JetsAreBounded : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∃ C : ℝ, ∀ N, Odd N → ∀ m β d,
    ‖ι ((thetaJet Ω 1 N m β).coeff d)‖ ≤ C ^ (d.degree + 1)

def TransportsExist : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ (Ω' : Mat g ℂ) (c : ℂ), IsPeriodMatrix Ω' → (∀ β, ‖ι (c * null Ω' β - null Ω β)‖ ≤ δ) →
      Nonempty (Transport ι ε Ω Ω')

def TransportsAreRegular : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∃ ε₀ > (0 : ℝ), ∀ ε ≤ ε₀,
    ∀ (Ω' : Mat g ℂ) (t : Transport ι ε Ω Ω'), t.IsRegular

def TransportsAreNear : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∃ C : ℝ, ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ (Ω' : Mat g ℂ) (t : Transport ι ε Ω Ω') N, Odd N → ∀ m β d,
      ‖ι (t.scalar * (thetaJet Ω' t.deRham N (t.label N *ᵥ m) β).coeff d -
        (thetaJet Ω 1 N m β).coeff d)‖ ≤ δ * C ^ d.degree

def TranscendentalPointsExist : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∀ ε > (0 : ℝ), ∃ (Ω' : Mat g ℂ) (c : ℂ),
    Nonempty (Transport ι ε Ω Ω') ∧ IsAlgebraic ℚ_[2] (ι c) ∧ IsVarietyOver {c} Ω' ∧ ¬IsVarietyOver ∅ Ω'

structure IsDeRhamFrame (Ω : Mat g ℂ) (F : Mat (g + g) ℂ) : Prop where
  legendre : Fᵀ * riemannForm ℂ g * F = (2 * Real.pi * I : ℂ)⁻¹ • riemannForm ℂ g
  filtration : ∃ A : Mat g ℂ, IsUnit A ∧ firstKind F = A * periods Ω
  algebraic : ∀ S, IsVarietyOver S Ω → ∀ β β' d,
    (thetaJet Ω ((2 * Real.pi * I : ℂ) • F)⁻¹ 1 0 β).coeff d / null Ω β' ∈ algebraicOver S

def FramesExist : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∃ F, IsDeRhamFrame Ω F

def HomsAreAlgebraic : Prop :=
  ∀ (g g' : ℕ) (Ω : Mat g ℂ) (Ω' : Mat g' ℂ) S F F' φ, 0 < g → IsVarietyOver S Ω → IsVarietyOver S Ω' →
    IsDeRhamFrame Ω F → IsDeRhamFrame Ω' F' → IsHom Ω Ω' φ →
    ∀ i j, (F' * φ.map (Int.cast : ℤ → ℂ) * F⁻¹) i j ∈ algebraicOver S

end MainClauses.AnabelianReciprocity.ProP.Two
