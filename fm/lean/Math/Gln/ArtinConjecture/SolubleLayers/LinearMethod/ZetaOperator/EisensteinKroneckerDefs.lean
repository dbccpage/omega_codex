import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartzDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCover
noncomputable section
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op
open C.Rec Loc
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k]

def Witt : Subring ℂ_[p] := (Subring.closure {x | ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1}).topologicalClosure

structure Quad (𝔈 : Curve p) where
  seven_le : 7 ≤ p
  rank : Module.finrank ℚ k = 2
  σ : k →+* ℂ
  imag : ¬ NumberField.ComplexEmbedding.IsReal σ
  two : ∃ (x : k) (d : ℕ), d % 8 = 7 ∧ x ^ 2 = -(d : k)
  j : ℂ ≃+* PadicAlgCl p
  e : k →+* Q2 p
  coe_e : ∀ x, (e x : PadicAlgCl p) = j (σ x)
  dense : DenseRange e
  ζ_eq : ∀ n : ℕ, 𝔈.ζ n = j (Complex.exp (2 * π * Complex.I / (p : ℂ) ^ n))

variable {p k}

def ek (σ : k →+* ℂ) (ϕ : k → ℂ) (r j : ℕ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, ∑' l, ϕ l * (t * conj (σ l)) ^ r * conj (σ l) ^ (j + 1) * Complex.exp (-(t * (σ l * conj (σ l))))

def univariateClassicalVector (𝔈 : Curve p) (s : Bool) (Ψ : Q2 p → ℂ_[p]) (r j : ℕ) : M p Unit :=
  𝔈.cls s (fun a => Ψ (a ())) (fun x => 𝔈.coord s (!s) (x ()) ^ j) (.X () ^ r)

namespace Quad
variable {𝔈 : Curve p} (Q : Quad p k 𝔈)

def ι : ℂ →+* ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).comp Q.j

def emb : Bool → k →+* ℂ
  | true => Q.σ
  | false => NumberField.ComplexEmbedding.conjugate Q.σ

def per (Ω : ℂ_[p]) (a b : ℕ) : ℂ_[p] := Q.ι (-(2 * π * Complex.I)) ^ b / Ω ^ (a + b)

def val1 (s : Bool) (Ω : ℂ_[p]) (φ : k → ℤ) (Ψ : Q2 p → ℂ) (r j : ℕ) : ℂ_[p] :=
  Q.per Ω (r + 1) j * Q.ι (ek (Q.emb s) (fun l => φ l * Ψ (Q.e l)) r j)

structure IsEis (s : Bool) (Ω : ℂ_[p]) (μ : (k → ℤ) → Pole p Unit → ℂ_[p]) : Prop where
  ne : Ω ≠ 0
  witt : ∀ φ a, μ φ a ∈ Witt p
  val : ∀ φ, IsDiv p φ → ∀ Ψ : Q2 p → ℂ, IsLocallyConstant Ψ → HasCompactSupport Ψ → ∀ r j,
    M.pair (μ φ) (univariateClassicalVector 𝔈 s (Q.ι ∘ Ψ) r j) = Q.val1 s Ω φ Ψ r j

end Quad
end ArtinSoluble.L.Op
