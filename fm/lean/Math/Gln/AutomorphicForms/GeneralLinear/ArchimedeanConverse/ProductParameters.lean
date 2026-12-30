import Gln.AutomorphicForms.GeneralLinear.Background.ExponentsAdd
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ))

def IsProductDecomposition₄ (S : Finset (Pl k)) (c d : Form k) (a b : Sys k) (m : Multiset (ℝ × Form k × Sys k)) : Prop :=
  Par c S a ∧ Par d S b ∧ MembersHaveParameters m S ∧ ∀ v ∉ S, ten (a v) (b v) = shiftedSatakeUnion m v
def pc (a : Multiset (ℤ × ℂ)) (s : ℂ) : ℕ := ((lR a).filter fun p => ∃ j : ℕ, s + p = -j).card
def TensorParameterPoleBound (τ : k →+* ℂ) : Prop := ∀ S c d a b m, IsProductDecomposition₄ S c d a b m → 2 ≤ c.n * d.n → ∀ s : ℂ, 1 / 2 ≤ s.re →
  (tR (P c τ) (P d τ)).count (0, -s) ≤ pc (lsm m P τ) s
def AdP (τ : k →+* ℂ) : Prop := ∀ S c d a b m, IsProductDecomposition₄ S c d a b m → pR (lsm m P τ) = pR (tR (P c τ) (P d τ))
def ThP : Prop := ∀ l : (k →+* ℂ) → ℕ, (∀ τ, 0 < l τ) → ∃ θ : Form k, θ.IsTemperedAtAlmostAllPlaces ∧ θ.n = 2 ∧ ∀ τ, P θ τ = {((l τ : ℤ), 0), (-(l τ : ℤ), 0)}
def TemperedParametersImaginary : Prop := ∀ θ : Form k, θ.IsTemperedAtAlmostAllPlaces → ∀ τ, ∀ x ∈ P θ τ, x.2.re = 0
structure Top [IsTotallyReal k] : Prop where
  p0 : ArchimedeanParameterAssignment P
  wp : ProductsOffCofinalSets k
  ad : ∀ τ, AdP P τ
  th : ThP P
  tm : TemperedParametersImaginary P

def St_cnt : Prop := ∀ (b : Multiset (ℤ × ℂ)) (s : ℂ), 1 / 2 ≤ s.re → b.count (0, -s) ≤ pc b s ∧ ((∀ x ∈ b, |x.2.re| < 1) → pc b s = b.count (0, -s))

end GeneralLinearForms.ArchimedeanConverse
