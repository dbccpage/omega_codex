import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.FibreSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds
open Matrix Filter MumfordTateTateForms MumfordTateTateForms.LG Comparison

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime]

variable (p) in
def LogarithmicGrowth : Prop := ForAllFibres p fun Φ ι _ z => Φ.Good ι z

namespace Slow

section
variable (Φ : Raw K₀ n g) (ι : ℂ →+* ℂ_[p]) (r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b) (y : Fin n → ℂ)

def thetaNorm (u : Fin g → ℂ) : ℝ := ‖fun i => ι (Φ.θ i y u)‖

def heisenberg (d : ℕ) (t : Fin (g + g) → ℂ) (s : (Fin g → ℂ) → ℂ) (u : Fin g → ℂ) : ℂ :=
  Complex.exp (-((Φ.η y *ᵥ t) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ t + u))) ^ d * s (Φ.P y *ᵥ t + u)

def secondKind (a : Fin g → ℂ) (P Q : (Fin g → ℂ) → ℂ) (u : Fin g → ℂ) : ℂ :=
  fderiv ℂ (form Φ r y none) u a / form Φ r y none u - P u / Q u

structure IsGenericFilter (𝓖 : Filter (Fin g → ℂ)) : Prop where
  neBot : 𝓖.NeBot
  tendsto_add : ∀ v, Tendsto (v + ·) 𝓖 𝓖
  tendsto_double : Tendsto (fun u => u + u) 𝓖 𝓖
  norm_eq : ∀ (G : MvPolynomial Φ.ι ℂ) (e : ℕ), G.IsHomogeneous e → (∀ d, ‖ι (G.coeff d)‖ ≤ 1) →
    ‖ι (LevelRing.frm Φ y G 0)‖ = 1 → ∀ᶠ u in 𝓖, ‖ι (LevelRing.frm Φ y G u)‖ = thetaNorm Φ ι y u ^ e

end

variable (p)

def GenericFilterExists : Prop := ForAllFibres p fun Φ ι _ y => ∃ 𝓖, IsGenericFilter Φ ι y 𝓖

def GaussNormBound : Prop := ForAllFibres p fun Φ ι r y =>
  ∀ F U 𝓖 (P : MvPolynomial Φ.ι ℂ), IsModel Φ ι r y F U → IsGenericFilter Φ ι y 𝓖 →
    letI h := MvPolynomial.aeval U (P.map ι)
    letI f u := ι (MvPolynomial.eval (fun i => ratio Φ r y i u) P)
    (∀ M, BoundedBy M h → ∀ᶠ u in 𝓖, ‖f u‖ ≤ M) ∧
      (BoundedBy 1 h → MvPowerSeries.constantCoeff h = 1 → ∀ᶠ u in 𝓖, ‖f u‖ = 1)

def SchurRelation : Prop := ForAllFibres p fun {_ _ g} Φ _ _ y =>
  ∀ d ≠ 0, ∀ s ∈ LevelRing.Th Φ y d, ∀ s' ∈ LevelRing.Th Φ y d, ∀ u v,
    ∑ m : Fin (g + g) → Fin (16 * d), heisenberg Φ y d (rq (4 * d) (LevelRing.iz m)) s u *
      heisenberg Φ y d (-rq (4 * d) (LevelRing.iz m)) s' v = (16 * d) ^ g * (s' u * s v)

def DyadicPoints : Prop := ForAllFibres p fun Φ ι _ y => ∀ (j : ℕ) m,
  (∀ u, ‖fun i => ι (Φ.Ψ i (rq (2 ^ j) m) y u)‖ = thetaNorm Φ ι y u) ∧
    ∀ i k, ‖ι (pd k (Φ.Ψ i (rq (2 ^ j) m) y) 0)‖ ≤ 1

def MaximumPrinciple : Prop := ForAllFibres p fun Φ ι _ y =>
  ∀ 𝓖 (j : ℕ) (M : ℝ), IsGenericFilter Φ ι y 𝓖 → ∀ s ∈ LevelRing.Th Φ y (2 ^ j),
    (∀ᶠ u in 𝓖, ‖ι (s u)‖ ≤ M * thetaNorm Φ ι y u ^ 2 ^ j) →
    ‖ι (s 0)‖ ≤ M ∧ ∀ k, ‖ι (pd k s 0)‖ ≤ M

def Rigidity : Prop := ForAllFibres p fun Φ ι r y =>
  ∀ 𝓖 (e j : ℕ) a (M : ℝ), IsGenericFilter Φ ι y 𝓖 → e + 1 = 2 ^ j →
    ∀ P ∈ LevelRing.Th Φ y e, ∀ Q ∈ LevelRing.Th Φ y e, Q 0 = 1 →
    (∀ᶠ u in 𝓖, ‖ι (Q u)‖ = thetaNorm Φ ι y u ^ e) →
    (∀ᶠ u in 𝓖, ‖ι (secondKind Φ r y a P Q (u + u) - 2 * secondKind Φ r y a P Q u)‖ ≤ M) →
    ∀ k, ‖ι (a k)‖ ≤ M ∧ ‖ι (pd k (fun u => P u / Q u) 0)‖ ≤ M

end Slow
end MainClauses.AnabelianReciprocity.ProP.Seeds
