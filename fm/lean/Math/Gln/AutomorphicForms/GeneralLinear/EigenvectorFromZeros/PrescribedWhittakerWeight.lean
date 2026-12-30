import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerWeightDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
structure ArchimedeanWeightVector [AdeleTopologyProperties k] (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k) (Θ₁ Θβ : G k (m + 1) → ℂ) (ai : GL (Fin m) (EE k) → ℂ) (ε : ℝ) : Prop where
  md : IsModulus₂ S M
  mg : ∃ r, HasModerateGrowthOfOrder r Θ₁ ∧ SmW r Θ₁
  inv : IsInvariantRationalUnipotentFromRow (m + 1) Θ₁
  cen : ∀ z, ∃ w : ℂ, ∀ g, Θ₁ (blockScalarDiagonal (m + 1) z * g) = w * Θ₁ g
  lev : Lev Set.univ M Θ₁
  sat : ∀ u ∉ S, Sat u Θ₁ (a u) ∧ Sat u Θβ (a u)
  mgβ : (∃ r, HasModerateGrowthOfOrder r Θβ) ∧ IsInvariantRationalUnipotentFromRow (m + 1) Θβ
  w : ∀ (x : GL (Fin m) (EE k)) y, glInfiniteComponent y = 1 → co c 0 Θ₁ (uh (jE x) * y) = ai x * co c 0 Θβ y
  ne : co c 0 Θβ 1 ≠ 0
  aic : Continuous ai ∧ ai 1 = 1 ∧ ∀ u h, Uni u → ai (u * h) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * ai h
  archWeightSupport : ∀ h, ai h ≠ 0 → ∃ u σ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ
def Deep (c : k) (S : Finset (Pl k)) (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (m : ℕ) (M₀ : (Ad k)ˣ) : Prop := IsModulus₂ S M₀ ∧ (∀ u ∈ S, ‖pv u M₀.val‖ < 1 ∧ ∀ x, ‖x‖ ≤ ‖pv u M₀.val‖ → psi (algebraMap k _ c * ev u x) = 1) ∧
  ∀ x ∈ KO u₀ m, (∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv u₀ M₀.val‖) → InJ u₀ δ 1 x ∧ chi u₀ δ ϖ₀ 1 x = 1

def PrescribedWeightArchimedeanData : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S : Finset (Pl k)) (a : Sys k) (Φ₀ : G k (m + 1) → ℂ), c ≠ 0 → AA c S a Φ₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ M Θ₁ Θβ ai, ArchimedeanWeightVector (m := m) c S M a Θ₁ Θβ ai ε
def PrescribedWeightFiniteData : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S : Finset (Pl k)) (a : Sys k) M Θ₁ Θβ ai ε (Ms : (Ad k)ˣ), c ≠ 0 → S.Nonempty → IsModulus₂ S Ms → ArchimedeanWeightVector (m := m) c S M a Θ₁ Θβ ai ε →
  ∃ M₀ M' Θ U, IsModulus₂ S M₀ ∧ (∀ u, ‖pv u M₀.val‖ ≤ ‖pv u Ms.val‖) ∧ PrescribedWeightVector (m := m) c S M₀ M' a Θ Θβ ai U ε
def St_deep : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (c : k) (S : Finset (Pl k)) (u₀ : Pl k) δ ϖ₀, 2 ≤ m → u₀ ∈ S → HasAddCharConductorMaximalIdeal u₀ δ → Unif u₀ ϖ₀ → ∃ Ms, Deep c S u₀ δ ϖ₀ m Ms ∧ ∀ M₀, IsModulus₂ S M₀ → (∀ u, ‖pv u M₀.val‖ ≤ ‖pv u Ms.val‖) → Deep c S u₀ δ ϖ₀ m M₀
def PrescribedWeightVectorConstruction : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S T : Finset (Pl k)) (u₀ : Pl k) δ ϖ₀ (a : Sys k) M₀ M Θ Θβ ai U ε, 2 ≤ m → T ⊆ S → u₀ ∈ S → u₀ ∉ T → HasAddCharConductorMaximalIdeal u₀ δ → Unif u₀ ϖ₀ → IsUnramifiedCharacterOff c (↑S \ ↑T) →
  ‖pv u₀ (algebraMap k (Ad k) c) - 1‖ < 1 → Deep c S u₀ δ ϖ₀ m M₀ → PrescribedWeightVector (m := m) c S M₀ M a Θ Θβ ai U ε → ε ≤ 1 / 2 → ∃ M' Θ' aw, PrescribedWeightTypedVector (m := m) c S T u₀ δ ϖ₀ M' a Θ' Θβ aw
def St_dif : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (F : G k (m + 1) → ℂ) (r N : ℕ) (M : (Ad k)ˣ), Continuous F → SmW r F → Lev Set.univ M F → ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (U : (ι → Ad k) → G k (m + 1)) (g₁ : G k (m + 1)) (ε : ℝ),
  Continuous U → (∀ x x', U (x + x') = U x * U x') → (∀ j : ℕ, 0 < j → avg (fun x => F (U (j • x) * g₁)) = 0) → ε ≤ 1 / 2 →
  (∀ x ∈ Set.univ.pi fun _ : ι => D0 k, ∃ y κ, ‖y.val - 1‖ ≤ ε ∧ Near Set.univ 0 M κ ∧ g₁⁻¹ * U x * g₁ = jE y * κ) → ‖F g₁‖ ≤ C * ε ^ N * hh g₁ ^ r
def St_decay : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) u₀ u₁ δ ϖ₀ M (F : G k (m + 1) → ℂ), 2 ≤ m → TwoPlaceDecayHypotheses S u₀ u₁ δ ϖ₀ M F → ∀ g₀, Ofs S g₀ → ∀ (ν : ℕ) (b : ℝ), ∃ (C : ℝ) (r : ℕ), ∀ (y : GL (Fin (m + 1)) (EE k)) (h : G k m), lnd h ≤ b →
  ‖F (uh h * (jE y * g₀))‖ ≤ C * nm y ^ r * Real.exp (ν * lnd h)

end GeneralLinearForms.EigenvectorFromZeros
