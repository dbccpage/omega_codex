import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EqualRoots

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def hN (h : G k m) : ℝ := ⨅ y : {y : G k m // Uni y}, hh (y.1 * h)
def ci (χ : (Ad k)ˣ →* ℂ) : (Ad k)ˣ →* ℂ := χ.comp invMonoidHom
def tw (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) : G k m → ℂ := fun h => Ξ h * χ (GeneralLinearGroup.det h)
def off (u : Pl k) (h : G k n) : G k n := h * (finitePlaceEmbedding u (gv u h))⁻¹
def B0 (k : Type) [Field k] [NumberField k] (m : ℕ) : Set (G k m) := {y | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2 ∧ ∀ u, gv u y ∈ KO u m}

section
variable [AdeleTopologyProperties k]
def wH (c : k) (Φ : G k (m + 1) → ℂ) : G k m → ℂ := fun h => co c 0 Φ (up m.le_succ h)
def UnfoldedPairIntegral (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) (s : ℂ) : ℂ := zt (-c) (wH c Φ) (tw Ξ χ) (s - 1 / 2)
structure Gd (u₁ : Pl k) (c : k) (Φ : G k (m + 1) → ℂ) : Prop where
  cont : Continuous Φ
  inv : IsInvariantRationalUnipotentFromRow (m + 1) Φ
  z : ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u₁ g)} Φ
  gg : IsGaugeDominated (wH c Φ)
def mK (u : Pl k) (f : GL (Fin m) (u.adicCompletion k) → ℂ) : ℂ := (∫ y in B0 k m, f (gv u y) ∂Measure.haar) / ((Measure.haar : Measure (G k m)) (B0 k m)).toReal
def LocalTorusSeries (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (f : GL (Fin m) (u.adicCompletion k) → ℂ) : ℂ := ∑' l : Fin m → ℤ, (q u : ℂ) ^ twoRhoPairing l * mK u fun κ => f (dg (fun j => ϖ ^ l j) * κ)
def Lc (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (f : GL (Fin m) (u.adicCompletion k) → ℂ) (j : ℤ) : ℂ :=
  ∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, (q u : ℂ) ^ twoRhoPairing l.1 * mK u fun κ => f (dg (fun j => ϖ ^ l.1 j) * κ)
end

def FactorsOverPlaces (P : Finset (Pl k)) (A : G k n → ℂ) (w : ∀ u : Pl k, GL (Fin n) (u.adicCompletion k) → ℂ) (κ : G k n → ℂ) : Prop :=
  (∀ h, A h = (∏ u ∈ P, w u (gv u h)) * κ h) ∧ ∀ u ∈ P, ∀ x h, κ (h * finitePlaceEmbedding u x) = κ h
def SmN (u : Pl k) (f : GL (Fin m) (u.adicCompletion k) → ℂ) : Prop := (∀ y g, Uni y → f (y * g) = f g) ∧
  ∃ t : u.adicCompletion k, t ≠ 0 ∧ ∀ κ ∈ KO u m, (∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖t‖) → ∀ g, f (g * κ) = f g

end GeneralLinearForms.GammaMultiplicativity
