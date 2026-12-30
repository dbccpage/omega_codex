import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.Defs

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def IsJ (Ω : Mat ℂ g) (ξ : Mat ℝ (g + g)) : Prop := NormalizedPeriodMatrix Ω * cx ξ = I • NormalizedPeriodMatrix Ω
def Loc (w : Ten ℤ J (g + g)) : Set (Mat ℂ g) :=
  {Ω | Sieg Ω ∧ ∃ ξ, IsJ Ω ξ ∧ der ξ (fun i => (w i : ℝ)) = 0}
def ln (w : Ten ℤ J (g + g)) : Submodule ℚ (Ten ℚ J (g + g)) :=
  Submodule.span ℚ {fun i => (w i : ℚ)}
def Red (C : ℝ) (u : Mat ℂ g) : Prop :=
  Sieg u ∧ (∀ i j, |(u i j).re| ≤ 1) ∧ (∀ i, 1 ≤ C * (u i i).im) ∧
    (∀ i j, |(u i j).im| ≤ C * (u j j).im) ∧
    ∀ x : Fin g → ℝ, ∑ i, (u i i).im * x i ^ 2 ≤ C * (x ⬝ᵥ u.map im *ᵥ x)
def Bd (H : ℝ) (u : Mat ℂ g) : Prop := Reg H u ∧ nm u ≤ H
def Act (β : Mat ℤ (g + g)) (Ω u A : Mat ℂ g) : Prop :=
  Sieg Ω ∧ Sieg u ∧ IsUnit A ∧ NormalizedPeriodMatrix Ω * β.map (↑) = A * NormalizedPeriodMatrix u
def HolS (Ψ : Mat ℂ g → ℂ) : Prop :=
  ∀ (d : ℕ) (X : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → Mat ℂ g), IsOpen X → (∀ z ∈ X, Sieg (Φ z)) →
    (∀ i j, DifferentiableOn ℂ (fun z => Φ z i j) X) → DifferentiableOn ℂ (fun z => Ψ (Φ z)) X

abbrev FactorCharacteristic (g : ℕ) := ℂ × (Fin (g + g) → ℝ)
def Lev (M : ℕ) (p : FactorCharacteristic g) : Prop := ‖p.1‖ = 1 ∧ ∃ m, p.2 = rr M m
noncomputable def sec (Ω : Mat ℂ g) (p : FactorCharacteristic g) : (Fin (g + g) → ℝ) → ℂ := p.1 • tr p.2 (thetaConstantWithChar Ω)
noncomputable def jt (Ω : Mat ℂ g) (p : FactorCharacteristic g) (L : List (Fin g)) : ℂ :=
  p.1 * L.foldr pd (hth Ω p.2) 0
noncomputable def sup (Ω : Mat ℂ g) : ℝ := ⨆ x, ‖thetaConstantWithChar Ω x‖

section
variable (Ω : Mat ℂ g) (y : Option (Fin g) → FactorCharacteristic g)
noncomputable def ScaledThetaMatrixD : Mat ℂ g := of fun j i =>
  jt Ω (y none) [] * jt Ω (y (some j)) [i] - jt Ω (y (some j)) [] * jt Ω (y none) [i]
noncomputable def ScaledThetaMatrixQ : Mat ℂ g := of fun i l =>
  jt Ω (y none) [] * jt Ω (y none) [i, l] - jt Ω (y none) [i] * jt Ω (y none) [l]
noncomputable def dn : ℂ := jt Ω (y none) [] ^ 2 * (ScaledThetaMatrixD Ω y).det
noncomputable def InversePeriodBlockMatrix : Mat ℂ (g + g) :=
  blk 0 (-(2 * Real.pi * I)⁻¹ • (1 : Mat ℂ g)) 1 ((2 * Real.pi * I)⁻¹ • Ω)
noncomputable def ScaledInverseBlockMatrix : Mat ℂ (g + g) :=
  blk (jt Ω (y none) [] ^ 4 • (ScaledThetaMatrixD Ω y).adjugate) 0
    (jt Ω (y none) [] ^ 2 • (ScaledThetaMatrixQ Ω y * (ScaledThetaMatrixD Ω y).adjugate)) ((ScaledThetaMatrixD Ω y).det • (ScaledThetaMatrixD Ω y)ᵀ)
noncomputable def num (w : Ten ℤ J (g + g)) : Ten ℂ J (g + g) :=
  ev (fun i => (w i : ℂ)) (InversePeriodBlockMatrix Ω * ScaledInverseBlockMatrix Ω y)
end

abbrev Ix3 (g d e : ℕ) := Option (Fin g) ⊕ Fin d ⊕ Fin e
noncomputable def vec (Ω : Mat ℂ g) (p : Ix3 g d e → FactorCharacteristic g) (w : Ten ℤ J (g + g))
    (s : J → Fin (g + g)) : Option (Option (Fin d)) → ℂ
  | none => jt Ω (p (.inl none)) [] * dn Ω (p ∘ .inl) ^ Fintype.card J
  | some none => jt Ω (p (.inl none)) [] * num Ω (p ∘ .inl) w s
  | some (some i) => jt Ω (p (.inr (.inl i))) [] * dn Ω (p ∘ .inl) ^ Fintype.card J
noncomputable def chiP (Ω : Mat ℂ g) (p : Ix3 g d e → FactorCharacteristic g) : ℂ := ∏ a, jt Ω (p (.inr (.inr a))) []
noncomputable def rho (m e : ℕ) (Ω : Mat ℂ g) : ℝ :=
  √((Ω.map im).det) ^ m / sup Ω ^ (1 + (2 * g + 2) * m + e)
noncomputable def HodgeLocusAuxFunction (κ : ℕ) (P : MvPolynomial (Option (Option (Fin d))) ℂ) (p : Ix3 g d e → FactorCharacteristic g)
    (w : Ten ℤ J (g + g)) (s : J → Fin (g + g)) (Ω : Mat ℂ g) : ℝ :=
  ‖MvPolynomial.eval (vec Ω p w s) P‖ * (‖chiP Ω p‖ * rho (Fintype.card J) e Ω) ^ κ
def Move {ι : Type} (β : Mat ℤ (g + g)) (p p' : ι → FactorCharacteristic g) : Prop :=
  ∀ Ω u A, Act β Ω u A → ∃ c : ℂ, c ≠ 0 ∧ sup Ω = ‖c‖ * sup u ∧
    ∀ i x, sec Ω (p i) (qr (zq β) *ᵥ x) = c * sec u (p' i) x
def Off (q : Fin e → FactorCharacteristic g) : Prop := ∀ i, ∃ a, ∀ m : ℤ, fs (q a).2 i ≠ m
def Sep (q : Fin e → FactorCharacteristic g) : Prop := ∀ β : Mat ℤ (g + g), IsSymplecticMatrix β → ∀ i, ∃ a, ∀ m : ℤ,
  2 * (qr (zq β) *ᵥ (q a).2) i ≠ m
def ProjectiveImmersionSiegel (g : ℕ) : Prop := ∀ (U : Set ℂ) (W : ℂ → Mat ℂ g) (c : ℂ), IsOpen U → 0 ∈ U →
  (∀ i j, DifferentiableOn ℂ (fun t => W t i j) U) → (∀ t ∈ U, Sieg (W t)) →
  (∀ N m, N ≠ 0 → deriv (fun t => thetaConstantWithChar (W t) (rr N m)) 0 = c * thetaConstantWithChar (W 0) (rr N m)) →
  ∀ i j, deriv (fun t => W t i j) 0 = 0
def HasRed (g : ℕ) (C : ℝ) : Prop :=
  ∀ Ω : Mat ℂ g, Sieg Ω → ∃ β u A, IsSymplecticMatrix β ∧ Red C u ∧ Act β Ω u A
structure Slice (w : Ten ℤ J (g + g)) (k : Mat ℝ (g + g)) (d : ℕ) where
  L : (Fin d → ℂ) →ₗ[ℂ] Mat ℂ (g + g)
  X : Set (Fin d → ℂ)
  op : IsOpen X
  bal : Balanced ℂ X
  zero : (0 : Fin d → ℂ) ∈ X
  stab : ∀ z, 1 + L z ∈ stabG (bc ℂ (ln w))
  inU : ∀ z ∈ X, InU (cx k * (1 + L z))
  img : (fun z => per (cx k * (1 + L z))) '' X = Loc w
  imm : ∀ z, (∀ i j, deriv (fun t : ℂ => per (cx k * (1 + L (t • z))) i j) 0 = 0) → z = 0
  prop : ∀ H, ∃ K, IsCompact K ∧ K ⊆ X ∧ ∀ z ∈ X, Bd H (per (cx k * (1 + L z))) → z ∈ K
  bd : ∀ K, IsCompact K → K ⊆ X → ∃ H, ∀ z ∈ K, Bd H (per (cx k * (1 + L z)))

end MumfordTateTateForms.AH
