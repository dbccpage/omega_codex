import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.OperatorPolynomialDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def peL {X ι : Type} (L : List ι) (e : ι → (X → ℂ) → X → ℂ) (P : MvPolynomial ι ℂ) (F : X → ℂ) (g : X) : ℂ :=
  ∑ n ∈ P.support, P.coeff n * L.foldr (fun i G => (e i)^[n i] G) F g
def L2 (m : ℕ) : List (Fin m ⊕ Fin m) := (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def OnI (S : Finset (Pl k)) (h : G k m) : Prop := ∀ u ∉ S, gv u h = 1
def SmW (r : ℕ) (F : G k (m + 1) → ℂ) : Prop := ∀ N : ℕ, ∃ C : ℝ, ∀ (y : GL (Fin (m + 1)) (EE k)) g, ‖y.val - 1‖ ≤ 1 / 2 →
  ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * F (g * jE (y ^ j))‖ ≤ C * ‖y.val - 1‖ ^ N * hh g ^ r
def mU [AdeleTopologyProperties k] (F : G k (m + 1) → ℂ) (g : G k (m + 1)) : ℂ := avg fun x : Fin m → Ad k => F (row x * g)
structure TwoPlaceDecayHypotheses [AdeleTopologyProperties k] (S : Finset (Pl k)) (u₀ u₁ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (M : (Ad k)ˣ) (F : G k (m + 1) → ℂ) : Prop where
  md : IsModulus₂ S M
  mg : ∃ r, HasModerateGrowthOfOrder r F ∧ SmW r F
  inv : IsInvariantRationalUnipotentFromRow (m + 1) F
  lev : Lev Set.univ M F
  u0 : u₀ ∈ S ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀
  typ : ∀ u x g, InJ u₀ δ u x → F (g * uh (finitePlaceEmbedding u₀ x)) = chi u₀ δ ϖ₀ u x * F g
  u1 : u₁ ∈ S
  mu : ∀ g, (∃ h, gv u₁ g = up m.le_succ h) → mU F g = 0

end GeneralLinearForms.EigenvectorFromZeros
