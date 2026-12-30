import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.TaylorBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.TaylorFiniteOrderAtCusp
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

def Rad (p : ℂ⟦X⟧) : Prop := ∀ t : ℂ, ‖t‖ < 1 → Summable fun j => coeff j p * t ^ j
def HasExponentialExpansion (lq : ℂ → ℂ) (N : ℕ) (h : ℂ → ℂ) (p : ℂ⟦X⟧) : Prop := Rad p ∧ ∀ w, 0 < w.im → At p (exp (lq w / N)) (h w)
abbrev cj (σ : ℂ ≃+* ℂ) (p : ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.map (σ : ℂ →+* ℂ) p
abbrev zs (p : ℤ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) p
def Ari (p : ℂ⟦X⟧) : Prop := (∃ c : ℕ, c ≠ 0 ∧ ∀ j, IsIntegral ℤ (c * coeff j p)) ∧ (Set.range fun σ => cj σ p).Finite
structure Par (rad : ℝ) (lq : ℂ → ℂ) : Prop where
  neg : ∀ w, 0 < w.im → (lq w).re < 0
  uniq : ∀ N p, N ≠ 0 → HasExponentialExpansion lq N 0 p → p = 0
  z : ∃ p, HasExponentialExpansion lq 1 (fun w => rad * exp (I * w)) (zs p)
  inv : ∃ p, HasExponentialExpansion lq 1 (fun w => (1 - rad * exp (I * w))⁻¹) (zs p)
  conv : ∃ M : ℕ, M ≠ 0 ∧ ∀ N, N ≠ 0 → ∃ Ψ : ℂ⟦X⟧ → ℂ⟦X⟧, (∀ σ p, cj σ (Ψ p) = Ψ (cj σ p)) ∧
    (∀ p, Ari p → (∀ σ, Rad (cj σ p)) → HasGeometricCoefficientBound M (Ψ p)) ∧ ∀ h p, HasExponentialExpansion lq N h p → (∀ w, 0 < w.im → h (w + 2 * π) = h w) →
      ∀ w, 0 < w.im → At (Ψ p) (rad * exp (I * w)) (h w)

structure Tors (Δ : Cusped K n) where
  S_eq : Δ.S = {0, 1}
  lq : ℂ → ℂ
  par : Par Δ.rad lq
  per : ∃ g, Δ.ρ g *ᵥ Δ.δ = Δ.δ ∧ ∀ w, 0 < w.im → Δ.κ (w + 2 * π) = g • Δ.κ w
  u : ∀ N : ℕ, ℕ → (Fin n → ZMod N) → UniversalCover₂ Δ.x → ℂ
  p : ∀ N : ℕ, ℕ → (Fin n → ZMod N) → ℂ⟦X⟧
  χ : ∀ N : ℕ, (ℂ ≃+* ℂ) →* ZMod N
  d : ∀ N : ℕ, (ℂ ≃+* ℂ) →* Matrix (Fin n) (Fin n) (ZMod N)
  mod : ∀ N k a, N ≠ 0 → Mod (u N k a)
  mon : ∀ N k a g y, N ≠ 0 → u N k a (g • y) = u N k (md N (Δ.ρ g⁻¹) *ᵥ a) y
  sep : ∀ N a b y, N ≠ 0 → (∀ k, u N k a y = u N k b y) → a = b
  ex : ∀ N k a, N ≠ 0 → HasExponentialExpansion lq N (fun w => u N k a (Δ.κ w)) (p N k a) ∧ Ari (p N k a)
  gal : ∀ N k a σ, N ≠ 0 → cj σ (p N k a) = p N k (χ N σ • d N σ *ᵥ a)
  fix : ∀ N σ, N ≠ 0 → d N σ *ᵥ (fun c => (Δ.δ c : ZMod N)) = fun c => (Δ.δ c : ZMod N)
  character_castHom_compatible : ∀ {M N : ℕ} (h : M ∣ N), N ≠ 0 → ∀ σ, ZMod.castHom h (ZMod M) (χ N σ) = χ M σ
  u_compatible : ∀ {M N : ℕ} (h : M ∣ N), N ≠ 0 → ∀ k, ∃ c : ℚ, ∀ a y,
    u M k (fun i => ZMod.castHom h (ZMod M) (a i)) y = c * u N k ((N / M : ℕ) • a) y
namespace Tors
variable {Δ : Cusped K n} (T : Tors Δ)
def gens (N : ℕ) : Set (UniversalCover₂ Δ.x → ℂ) :=
  {fun y => y.1.1, fun y => y.1.1⁻¹, fun y => (1 - y.1.1)⁻¹} ∪ {F | ∃ k a, F = T.u N k a}
def B (N : ℕ) : Subalgebra ℂ (UniversalCover₂ Δ.x → ℂ) := Algebra.adjoin ℂ (T.gens N)
def B₀ (N : ℕ) : Subring (UniversalCover₂ Δ.x → ℂ) := Subring.closure (T.gens N ∪ {F | ∃ c : ℂ, IsAlgebraic ℚ c ∧ F = fun _ => c})
structure Conj (N : ℕ) where
  c : (ℂ ≃+* ℂ) → (UniversalCover₂ Δ.x → ℂ) → UniversalCover₂ Δ.x → ℂ
  mem : ∀ σ, ∀ F ∈ T.B N, c σ F ∈ T.B N
  add : ∀ σ, ∀ F ∈ T.B N, ∀ G ∈ T.B N, c σ (F + G) = c σ F + c σ G ∧ c σ (F * G) = c σ F * c σ G
  const : ∀ σ (a : ℂ), c σ (fun _ => a) = fun _ => σ a
  z : ∀ σ, c σ (fun y => y.1.1) = fun y => y.1.1
  u : ∀ σ k a, c σ (T.u N k a) = T.u N k (T.χ N σ • T.d N σ *ᵥ a)
  one : ∀ F ∈ T.B N, c 1 F = F
  mul : ∀ σ σ', ∀ F ∈ T.B N, c (σ * σ') F = c σ (c σ' F)
  ex : ∀ F ∈ T.B₀ N, ∃ e₀, ∀ e ≥ e₀, ∃ p, Ari p ∧ ∀ σ, HasExponentialExpansion T.lq N (fun w => (Δ.κ w).1.1 ^ e * c σ F (Δ.κ w)) (cj σ p)
structure Pin {N : ℕ} (C : T.Conj N) (r : (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin n) (Fin n) (ZMod N)) where
  g : (ℂ ≃ₐ[K] ℂ) → Δ.G
  r_eq : ∀ σ, r σ = md N (Δ.ρ (g σ)⁻¹) * T.d N σ.toRingEquiv
  val : ∀ σ, ∀ F ∈ T.B N, σ (F (o Δ.x)) = C.c σ.toRingEquiv F (g σ • o Δ.x)
  tr : ∀ σ (h : Δ.G), ∃ h' : Δ.G, md N (Δ.ρ h') * T.d N σ = T.d N σ * md N (Δ.ρ h) ∧
    ∀ F ∈ T.B N, C.c σ (fun y => F (h • y)) = fun y => C.c σ F (h' • y)
end Tors

def th2 (τ : ℂ) : ℂ := exp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ
def th3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ
def thetaFour (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ
def tA (τ : ℂ) : ℂ := th2 τ ^ 4
def tB (τ : ℂ) : ℂ := thetaFour τ ^ 4
def tC (τ : ℂ) : ℂ := th3 τ ^ 4
def lam (τ : ℂ) : ℂ := tA τ / tC τ
def f0 (τ : ℂ) : ℂ := th3 τ ^ 2
def zd (F : ℂ → ℂ) (τ : ℂ) : ℂ := deriv F τ / (π * I * tB τ)
def LambdaComplexDomain : Set ℂ := {τ | 0 < τ.im}
def HasQExpansion₂ (N : ℕ) (F : ℂ → ℂ) (p : ℂ⟦X⟧) : Prop := HasExponentialExpansion (fun τ => π * I * τ) N F p
def den (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := γ 1 0 * τ + γ 1 1
def mobiusAction (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ • τ : ℍ) : ℂ)
def InG (γ : SL(2, ℤ)) : Prop := ∀ τ : ℍ, lam (mobiusAction γ τ) = lam τ ∧ f0 (mobiusAction γ τ) = den γ τ * f0 τ
def ModerateAtCusps (F : ℂ → ℂ) : Prop := DifferentiableOn ℂ F LambdaComplexDomain ∧ ∀ (γ : SL(2, ℤ)) (c : ℝ), 0 < c → ∃ C : ℕ, ∀ τ : ℍ, c ≤ τ.im →
  ‖F (mobiusAction γ τ)‖ ≤ (Real.exp τ.im * (2 + |τ.re|)) ^ C
abbrev S01 : Finset ℂ := {0, 1}
structure Unif (x : Pl S01) where
  τ : UniversalCover₂ x ≃ₜ ℍ
  hol : Hol fun y => (τ y : ℂ)
  lam_τ : ∀ y, lam (τ y) = y.1.1
  γ : FundamentalGroup (Pl S01) x →* SL(2, ℤ)
  mem : ∀ g, InG (γ g)
  onto : ∀ h, InG h → ∃ g, γ g = h
  eqv : ∀ g y, τ (g • y) = γ g • τ y
open Classical in
def eis (N k : ℕ) (a : Fin 2 → ZMod N) (ω : Fin 2 → ℂ) : ℂ := if a = 0 then 0 else
  ∑' v : {v : Fin 2 → ℤ // (fun i => (v i : ZMod N)) = a}, ((2 * π * I * (ω ⬝ᵥ fun i => (v.1 i : ℂ))) ^ (k + 3))⁻¹
def hyp : ℂ⟦X⟧ := .mk fun j => (j.centralBinom : ℂ) ^ 2 / 16 ^ j

end MumfordTateTateForms.Q.Le
