import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Algebra.InfiniteSum.Basic
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
abbrev V := Fin 2 → ℝ
def Lat (n : ℤ) (v : V) : Prop := ∀ k, ∃ m : ℤ, v k = (n * m : ℤ)
def zz (τ : ℂ) (v : V) : ℂ := τ * v 0 + v 1
def Pole (v : V) : Prop := Lat 2 (v - ![0, 1])
def ep : Fin 3 → V := ![![0, 0], ![1, 0], ![1, 1]]
def G2 (g : SL(2, ℤ)) : Prop := ∀ i j, (2 : ℤ) ∣ g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
def rm (v : V) (g : SL(2, ℤ)) : V := v ᵥ* (g.1.map (Int.cast : ℤ → ℝ))
def Loc (f : V → ℂ) (v : V) (c : ℂ) (n : ℤ) : Prop := ∃ (u : V → ℂ) (r : ℝ), 0 < r ∧
  ContinuousOn u (Metric.ball 0 r) ∧ (∀ h ∈ Metric.ball (0 : V) r, u h ≠ 0) ∧
  ∀ h ∈ Metric.ball (0 : V) r, h ≠ 0 → f (v + h) = c + zz Complex.I h ^ n * u h
def lam (W : ℍ → V → ℂ) (τ : ℍ) : ℂ := (W τ (ep 2) - W τ (ep 0)) / (W τ (ep 1) - W τ (ep 0))
structure PillowcaseCoordinate (W : ℍ → V → ℂ) : Prop where
  cont : ContinuousOn (fun x : ℍ × V => W x.1 x.2) {x | ¬ Pole x.2}
  inf : ∀ τ v, Pole v → Tendsto (fun x : ℍ × V => W x.1 x.2) (𝓝[{x | ¬ Pole x.2}] (τ, v)) (cocompact ℂ)
  eq_iff : ∀ τ v w, ¬ Pole v → ¬ Pole w → (W τ v = W τ w ↔ Lat 2 (v - w) ∨ Lat 2 (v + w))
  surj : ∀ τ c, ∃ v, ¬ Pole v ∧ W τ v = c
  eqv : ∀ g τ, G2 g → ∃ j : ℂ, j ≠ 0 ∧ ∀ v, ¬ Pole v → W (g • τ) v = j * W τ (rm v g)
  loc1 : ∀ v, ¬ Lat 1 v → Loc (W I) v (W I v) 1
  loc2 : ∀ v, Lat 1 v → ¬ Pole v → Loc (W I) v (W I v) 2
  loc3 : ∀ v, Pole v → Loc (W I) v 0 (-2)
structure PillowcaseLambda (W : ℍ → V → ℂ) : Prop where
  lam_inj : ∀ τ τ', lam W τ = lam W τ' → ∃ g, G2 g ∧ τ' = g • τ
  lam_open : IsOpenMap (lam W)
  lam_surj : ∀ c : ℂ, c ≠ 0 → c ≠ 1 → ∃ τ, lam W τ = c
def wp (τ : ℍ) (v : V) : ℂ := ∑' l : Fin 2 → ℤ,
  (1 / (zz τ v - 1 - 2 * (τ * l 0 + l 1)) ^ 2 - 1 / (2 * ((τ : ℂ) * l 0 + l 1)) ^ 2)
def WeierstrassCoordinateProperties : Prop := PillowcaseCoordinate wp
def ModularLambdaProperties : Prop := WeierstrassCoordinateProperties → PillowcaseLambda wp
end PadicSections.GrothendieckTeichmullerTheory.R
