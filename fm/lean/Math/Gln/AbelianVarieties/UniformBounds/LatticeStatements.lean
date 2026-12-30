import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open Matrix Module
open SiegelZilberPink (Pt ComparableToWeights)
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open SiegelEffective (Big)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : Sys Γ ι) (L' : Sys Γ κ)
def HasBoundedLeftInverses (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, Inj a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def ContainsCongruenceKernel (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, rd n (L.ρ s) = 1 → s ∈ Δ
def Spans (c D : ℕ) : Prop := ∀ Δ, ContainsCongruenceKernel L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => rd n (L.ρ s)).sum
def Lvl (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, rd n (L.ρ s) = a
def Dets (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (rd n (L.ρ s)).det)
def Idx (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => rd n (L.ρ s))
end

def LeftInverseOfProjection : Prop := Two fun L L' => ∀ χ N, Pol χ L → Proj (Hom (L.sum L') (L.sum L') ⊤) N → HasBoundedLeftInverses L L' N
def PrimitiveImageSummand : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, zc (ZMod n) a *ᵥ p = 0 → p = 0) → Inj a 1
def CommutingComplexStructureUnique : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  Riemann j E → Riemann j' E → hodge j = hodge j' → IsLieAbelian (hodge j) → j = j'
def PeriodBasesIntegralChange : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', IsBasis Λ P j →
  IsBasis Λ P' j' → j * j = -1 ∧ (IsLieAbelian (hodge j) → IsLieAbelian (hodge j'))
def DualSystemExistence : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, Inv χ L E → ∃ (L' : Sys Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ Inv χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * zc ℝ E' = (t : ℝ) • (L.jᵀ * zc ℝ E)⁻¹
def SpectralProjectorPositivity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def GramMatrixCramerBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  Big R → card ι ≤ R → Small X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ pw 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def SmallRiemannForm : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : Pt h) (j : Matrix ι ι ℝ) E w, IsScaleUpToGenus h R → Fac j τ →
  Core τ X → Riemann j E → ComparableToWeights (1 / (card ι + 1).factorial) (jᵀ * zc ℝ E) w →
    ∃ E₀, Riemann j E₀ ∧ ∀ a b, |E₀ a b| ≤ pw 24 R X
def SmallInvariantPolarisation : Prop := One fun L => ∀ h R X (τ : Pt h) χ, IsScaleUpToGenus h R → Fac L.j τ → Core τ X → Pol χ L → Full (L.sum L) ⊤ X →
  ∃ E, Inv χ L E ∧ E.det ≤ pw 30 R X
def DeterminantEqMultiplier : Prop := ∀ (k : Fld) (ι : Type) [Fintype ι] [DecidableEq ι] (L : Sys (FixingAutomorphisms k) ι), card ι = 2 →
  FiniteDimensional ℚ k → IsMarkedOver k L → Dets L (finrank ℚ k)
def IndexBoundOfLevel : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → Lvl L M → Dets L D → Idx L (D * M ^ 4)
def OpenImageLevelBound : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → Big R → Spans L (SiegelEffective.E k R) D →
  ∃ M, 0 < M ∧ M ≤ pw (k + 5) R D ∧ Lvl L M

end AbelianUniformBounds
