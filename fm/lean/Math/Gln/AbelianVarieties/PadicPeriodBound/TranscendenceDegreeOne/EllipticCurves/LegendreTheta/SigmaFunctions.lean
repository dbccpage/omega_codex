import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.SharpConditions

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

structure IsSig (t : ℂ) (s : Fin 4 → ℂ → ℂ) (P η : Fin 2 → ℂ) : Prop where
  ne : t ≠ 0 ∧ t ≠ 1
  an : ∀ i, Differentiable ℂ (s i)
  ind : LinearIndependent ℝ P
  leg : η 0 * P 1 - η 1 * P 0 = 2 * Real.pi * I
  per : ∀ i a, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ z, s i (z + P a) = ε * exp (η a * (z + P a / 2)) * s i z
  odd : ∀ z, s 0 (-z) = -s 0 z
  even : ∀ (i : Fin 3) z, s i.succ (-z) = s i.succ z
  one : deriv (s 0) 0 = 1 ∧ ∀ i : Fin 3, s i.succ 0 = 1
  zero : ∀ z, s 0 z = 0 → ∃ m n : ℤ, z = m * P 0 + n * P 1
  sq : ∀ (i : Fin 3) z, s i.succ z ^ 2 = deriv (s 0) z ^ 2 - s 0 z * deriv (deriv (s 0)) z - ![0, 1, t] i * s 0 z ^ 2
  wr : ∀ (i : Fin 3) z, deriv (s i.succ) z * s 0 z - s i.succ z * deriv (s 0) z = -(s (i + 1).succ z * s (i + 2).succ z)

structure SigFam where
  T : Set (Fin 1 → ℂ)
  y : (Fin 1 → ℂ) → Fin 1 → ℂ
  sec : (Fin 1 → ℂ) → (Fin 1 → ℂ) → Fin 1 → ℂ
  s : (Fin 1 → ℂ) → Fin 4 → ℂ → ℂ
  P : (Fin 1 → ℂ) → Fin 2 → ℂ
  η : (Fin 1 → ℂ) → Fin 2 → ℂ
  sig : ∀ τ ∈ T, IsSig (y τ 0) (s τ) (P τ) (η τ)
def SigFam.raw (F : SigFam) (l : ℕ) : Raw BaseSubfield₂ 1 1 where
  ι := Fin 4
  o := 0
  E := !![0, -1; 1, 0]
  b := 2 * l
  d := MvPolynomial.X 0 * (1 - MvPolynomial.X 0)
  T := F.T
  y := F.y
  sec := F.sec
  a := 0
  θ i τ z := F.s τ i (z 0)
  P τ := Matrix.of fun _ => F.P τ
  η τ := Matrix.of fun _ => F.η τ
structure Raw.Mov {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g) : Prop where
  dom : IsOpen Φ.T ∧ IsConnected Φ.T
  chart : AnalyticOnNhd ℂ Φ.y Φ.T ∧ ∀ z ∈ Φ.T, AnalyticAt ℂ (Φ.sec z) 0 ∧ Φ.sec z 0 = z ∧ ∀ᶠ ξ in nhds 0, Φ.y (Φ.sec z ξ) = Φ.y z + ξ
  an : AnalyticOnNhd ℂ Φ.a Φ.T ∧ (∀ i j, AnalyticOnNhd ℂ (fun y => Φ.per y i j) Φ.T) ∧
    ∀ i, AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 w.2) (Φ.T ×ˢ Set.univ)
  conn : ∀ ν, ∃ c : Mx g Φ.Reg, ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (c i s).1 y * Φ.per y s j
  heat : ∀ ν i, ∃ (α : Fin g × Fin g → Φ.Reg) (c : Φ.Reg), ∀ y ∈ Φ.T, ∀ x, partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) 0 =
    c.1 y * Φ.Ψ i x y 0 + ∑ s, (α s).1 y * pd s.1 (pd s.2 (Φ.Ψ i x y)) 0
def SigmaFibreStatement : Prop := ∀ (F : SigFam) (l : ℕ), l.Prime → Odd l → (F.raw l).Mov → (F.raw l).Fam l
def LegendreThetaStatement : Prop := ∃ (F : SigFam) (z : Fin 1 → ℂ), F.P z 1 = I * F.P z 0 ∧
  ∀ l ≠ 0, (F.raw l).Mov ∧ ((F.raw l).Fam l → Leg l (F.raw l) z)

end MumfordTateTateForms.LG
