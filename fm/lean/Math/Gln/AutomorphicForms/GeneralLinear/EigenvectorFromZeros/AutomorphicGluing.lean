import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def WeakApproximationDivisible : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (M : (Ad k)ˣ) (ε : ℝ) (ρ : EE k), 0 < ε → ∃ r : k,
  ‖pinf (algebraMap k (Ad k) r) - ρ‖ ≤ ε ∧ ∀ u ∈ S, ‖pv u (algebraMap k (Ad k) r)‖ ≤ ‖pv u M.val‖
def St_cell : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (y : GL (Fin (m + 1)) (EE k)), ∀ U ∈ 𝓝 y, ∃ (ρ : Fin m → EE k) (p : GL (Fin (m + 1)) (EE k)), HasLastRowZeroOffDiagonal p ∧ row ρ * p ∈ U
def St_dens : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (g : G k (m + 1)), IsModulus₂ S M → Ofs S g → ∀ U ∈ 𝓝 g, ∃ (r : Fin m → k) (y g' κ : G k (m + 1)),
  g' ∈ U ∧ Ofs S g' ∧ y ∈ Y1 S ∧ Near S 0 M κ ∧ rat (row r) * y = g' * κ
def St_inv2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (X : Dat k m) (x : G k (m + 1)), gv X.v x = 1 → (∀ g, X.Φ (g * x) = X.Φ g) → ∀ g, X.A (g * x) = X.A g ∧ X.B (g * x) = X.B g
def St_Bsm : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m), X.Bas → X.Dec → ∀ g ∈ SmallerGroupLocus X.S, Summable fun j : ℕ => X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (g * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)))
def SeriesGluingCompatibility : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (X : Dat k m), X.Bas → ContinuousOn X.B (SmallerGroupLocus X.S) → (∀ g ∈ Y1 X.S, X.A g = X.B g) → ∀ (b : Fin m → k) (g₁ g₂ κ : G k (m + 1)), Ofs X.S g₁ → Ofs X.S g₂ →
  Near X.S 0 X.M κ → rat (col m b) * g₁ = g₂ * κ → X.B g₁ = X.B g₂
def St_glue : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (X : Dat k m), X.Bas → ContinuousOn X.B (SmallerGroupLocus X.S) → (∀ g ∈ Y1 X.S, X.A g = X.B g) → ∀ γ (g₁ g₂ κ : G k (m + 1)), Ofs X.S g₁ → Ofs X.S g₂ →
  Near X.S 0 X.M κ → rat γ * g₁ = g₂ * κ → X.B g₁ = X.B g₂
def St_ext : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) (a : Sys k), X.Bas → X.Dec → (∀ γ (g₁ g₂ κ : G k (m + 1)), Ofs X.S g₁ → Ofs X.S g₂ → Near X.S 0 X.M κ → rat γ * g₁ = g₂ * κ → X.B g₁ = X.B g₂) →
  (∀ u ∉ X.S, Sat u X.Φ (a u)) → ∃ Φ' : G k (m + 1) → ℂ, (∃ r, HasModerateGrowthOfOrder r Φ') ∧ IsInvariantRationalUnipotentFromRow (m + 1) Φ' ∧ Lev Set.univ X.M Φ' ∧ (∀ u ∉ X.S, Sat u Φ' (a u)) ∧ ∀ g, Ofs X.S g → Φ' g = X.B g
def MirabolicWeakApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ), ∀ g ∈ CentreMirabolicLocus (m := m) S, ∃ γ : GL (Fin (m + 1)) k, HasLastRowZeroOffDiagonal γ ∧ Cong S M (rat γ * g)
def AutomorphicGluingAgreement : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (X : Dat k m) (Φ' : G k (m + 1) → ℂ), X.Bas → (∀ g ∈ Y1 X.S, X.A g = X.B g) → IsInvariantRationalUnipotentFromRow (m + 1) Φ' → Lev Set.univ X.M Φ' → (∀ g, Ofs X.S g → Φ' g = X.B g) →
  ∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g
def AutomorphicGluingExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) (a : Sys k), X.Bas → X.Dec → (∀ g ∈ Y1 X.S, X.A g = X.B g) → (∀ u ∉ X.S, Sat u X.Φ (a u)) →
  ∃ Φ' : G k (m + 1) → ℂ, (∃ r, HasModerateGrowthOfOrder r Φ') ∧ IsInvariantRationalUnipotentFromRow (m + 1) Φ' ∧ Lev Set.univ X.M Φ' ∧ (∀ u ∉ X.S, Sat u Φ' (a u)) ∧ ∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g

end GeneralLinearForms.EigenvectorFromZeros
