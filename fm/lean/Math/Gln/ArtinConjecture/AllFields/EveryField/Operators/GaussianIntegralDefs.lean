import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
noncomputable section
open scoped Classical
open Matrix
namespace ArtinAllFields.EF.Op.CurvedCycle
open ArtinSoluble.L.Op (IsThetaAdmissible frac)
open ArtinSoluble.Z.K (gauss)
variable (k L I : Type) {D : Type} [Field k] [NumberField k] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

structure Rad where
  α : I → Matrix I L k
  β : I → Matrix L I k
  zero : ∀ i j, α i * β j = 0

variable {L}

def sub (T : Set L) : Submodule k (L ⊕ I ⊕ I → k) := .pi {j | Sum.elim (· ∉ T) (·.isRight) j} fun _ => ⊥

variable {k I}

def Rad.ν (𝔯 : Rad k L I) (m : I → k) : Matrix (L ⊕ I ⊕ I) (L ⊕ I ⊕ I) k := ∑ i, m i • fromBlocks 0 (fromCols 0 (𝔯.β i)) (fromRows (𝔯.α i) 0) 0

variable (L) in
structure Data (σ : k →+* ℂ) (δ : D → I → k) extends Rad k L I where
  ϕ : (L ⊕ I ⊕ I → k) → ℂ
  (P R : MvPolynomial (L ⊕ I ⊕ I) ℂ)
  fair : ∀ T : Set L, T ≠ ∅ → T ≠ .univ → IsThetaAdmissible 1 {sub k I T} ϕ
  inv : ∀ d l, ϕ (l + toRad.ν (δ d) *ᵥ l) = ϕ l
  per : ∀ d, Function.Periodic ϕ (Sum.elim 0 (Sum.elim (δ d) 0))
  invP : ∀ m u, P.eval (u + u ᵥ* (toRad.ν m).map σ) = P.eval u
  invR : ∀ m z, R.eval (star (z + (toRad.ν m).map σ *ᵥ z)) = R.eval (star z)
  (P' R' : MvPolynomial L ℂ)
  evalP : ∀ u, P'.eval u = P.eval (Sum.elim u 0) * (of fun i => u ᵥ* (β i).map σ).det
  evalR : ∀ z, R'.eval (star z) = R.eval (Sum.elim (star z) 0) * star (of fun i => (α i).map σ *ᵥ z).det

namespace Data
variable {σ : k →+* ℂ} {δ : D → I → k} (G : Data L σ δ) (c : ℝ)

def form (s : L → ℝ) (ρ : ℝ) (τ : D → ℝ) : Matrix (L ⊕ I ⊕ I) (L ⊕ I ⊕ I) ℂ :=
  let g := 1 - ∑ d, (τ d : ℂ) • (G.ν (δ d)).map σ
  gᵀ * diagonal (fun j => ((Sum.elim s (Sum.elim (fun _ => ρ) fun _ => c) j : ℝ) : ℂ)) * g.map star

def straight : ℂ :=
  cube (susp (fun T : Set (D ⊕ L) => ∀ i, .inr i ∈ T) fun t => gauss (fun j =>
    let T := t.getD (Fintype.equivFin _ j) ∅
    G.form c (fun i => if .inr i ∈ T then 0 else 1) (if ∃ i, .inr i ∈ T then 0 else 1) fun d => if .inl d ∈ T then 1 else 0) (frac σ G.ϕ G.P G.R)) id

def u (z : L ⊕ I ⊕ I → ℂ) (x : D ⊕ L → ℝ) : L ⊕ I ⊕ I → ℂ := G.form (c * ⨆ i, x (.inr i)) (x ∘ .inr) (⨅ i, x (.inr i)) (x ∘ .inl) *ᵥ star z

def theta (o : L ⊕ I ⊕ I ≃ D ⊕ L) (x : D ⊕ L → ℝ) : ℂ := ∑' l, G.ϕ l * G.P.eval (G.u c (σ ∘ l) x) * G.R.eval (star (σ ∘ l)) *
  Complex.exp (-(σ ∘ l ⬝ᵥ G.u c (σ ∘ l) x)) * (of fun j => fderiv ℝ (G.u c (σ ∘ l)) x (Pi.single (o j) 1)).det

def curveThetaIntegral (o : L ⊕ I ⊕ I ≃ D ⊕ L) : ℂ := ∫ s in {s : L → ℝ | ∀ i, 0 < s i}, ∫ τ in Set.Icc (0 : D → ℝ) 1, G.theta c o (Sum.elim τ s)

def term (l : L → k) : ℂ := cosetSum (Set.range δ) fun y => G.ϕ (Sum.elim l (Sum.elim y 0))

def value : ℂ := (2 * Real.pi * Complex.I) ^ Fintype.card I * gauss (fun i => .single i i 1) (frac σ G.term G.P' G.R')

end ArtinAllFields.EF.Op.CurvedCycle.Data
