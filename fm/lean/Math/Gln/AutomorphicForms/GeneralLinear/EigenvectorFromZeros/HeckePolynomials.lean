import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TwoPlaceOperatorDefs
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.LocalGodementJacquetIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def IsSupportedOnEmbeddedSubgroup (S' : Finset (Pl k)) (μ : G k (m + 1) →₀ ℂ) : Prop := ∀ y ∈ μ.support, ∃ h : G k m, IsTrivialOffPlaces S' h ∧ y = uh h
def IsAutomorphicBoundedAlongSubgroup (g : G k (m + 1)) (F : G k (m + 1) → ℂ) : Prop := Continuous F ∧ IsInvariantRationalUnipotentFromRow (m + 1) F ∧ ∀ b : ℝ, ∃ C, ∀ h : G k m, lnd h ≤ b → ‖F (uh h * g)‖ ≤ C
def VanishesForLargeDet (S : Finset (Pl k)) (F : G k (m + 1) → ℂ) : Prop := ∀ g ∈ CentreMirabolicLocus S, ∃ b : ℝ, ∀ (h : G k m) (x : Fin m → Ad k), b < lnd h → F (uh h * (col m x * g)) = 0

def St_two : Prop := ∀ (k : Type) [Field k] [NumberField k], 1 < Module.finrank ℚ k → ∀ N : ℕ, N ≠ 0 → ∃ (p : ℕ) (u₂ u₃ : Pl k) (f₂ f₃ : ℕ), p.Prime ∧ ¬ p ∣ N ∧ u₂ ≠ u₃ ∧ 0 < f₂ ∧ 0 < f₃ ∧
  q u₂ = (p : ℝ) ^ f₂ ∧ q u₃ = (p : ℝ) ^ f₃ ∧ (p : 𝓞 k) ∈ u₂.asIdeal ∧ (p : 𝓞 k) ∈ u₃.asIdeal
def St_pi2 : Prop := ∀ m f₂ f₃ : ℕ, 0 < f₂ → 0 < f₃ → ∃ (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (d : ℕ), P ≠ 0 ∧
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun i : Fin m => (i.val + 1) * f₂) fun i : Fin m => (i.val + 1) * f₃) P d ∧
  ∀ (β β' : Fin m → ℂ) (t : ℂ), (∃ i j, i ≠ j ∧ β i = t ^ f₂ * β j) → (∃ i j, i ≠ j ∧ β' i = t ^ f₃ * β' j) →
    MvPolynomial.eval (Sum.elim (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1)) fun i : Fin m => (Finset.univ.val.map β').esymm (i.val + 1)) P = 0
def HeckePolynomialsAreTranslateSums : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (u u' : Pl k) ϖ ϖ', Unif u ϖ → Unif u' ϖ' → u ≠ u' →
  (∀ P : MvPolynomial (Fin m) ℂ, ∃ μ : G k (m + 1) →₀ ℂ, IsSupportedOnEmbeddedSubgroup {u} μ ∧ ∀ F, IsSmallerCompactInvariant u F → IsSmallerCompactInvariant u (pe (fun i : Fin m => ep u ϖ (i.val + 1)) P F) ∧ pe (fun i : Fin m => ep u ϖ (i.val + 1)) P F = act μ F) ∧
  ∀ P : MvPolynomial (Fin m ⊕ Fin m) ℂ, ∃ μ : G k (m + 1) →₀ ℂ, IsSupportedOnEmbeddedSubgroup {u, u'} μ ∧ ∀ F, IsSmallerCompactInvariant u F → IsSmallerCompactInvariant u' F →
    IsSmallerCompactInvariant u (peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P F) ∧
    IsSmallerCompactInvariant u' (peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P F) ∧
    peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P F = act μ F
def IsobaricHeckePolynomialOnePlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (u : Pl k) ϖ (P : MvPolynomial (Fin m) ℂ) (d : ℕ) (F : G k (m + 1) → ℂ) g (h0 : 0 < m) φ hφ (β : Multiset ℂ), Unif u ϖ →
  MvPolynomial.IsWeightedHomogeneous (fun i : Fin m => i.val + 1) P d → IsAutomorphicBoundedAlongSubgroup g F → IsSmallerCompactInvariant u F → gv u g = 1 → Pure ⟨m, h0, φ, hφ⟩ → Sat u φ β → (0 : ℂ) ∉ β → ∀ a b : ℝ,
  bd (fun h => pe (fun i : Fin m => ep u ϖ (i.val + 1)) P F (uh h * g) * φ h) a b = (√(q u) ^ d : ℂ)⁻¹ * MvPolynomial.eval (fun i : Fin m => β.esymm (i.val + 1)) P *
    bd (fun h => F (uh h * g) * φ h) (a + d * Real.log (q u)) (b + d * Real.log (q u))
def IsobaricHeckePolynomialTwoPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (u u' : Pl k) ϖ ϖ' (p f f' : ℕ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (d : ℕ) (F : G k (m + 1) → ℂ) g (h0 : 0 < m) φ hφ (β β' : Multiset ℂ), Unif u ϖ → Unif u' ϖ' → u ≠ u' →
  q u = (p : ℝ) ^ f → q u' = (p : ℝ) ^ f' → MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun i : Fin m => (i.val + 1) * f) fun i : Fin m => (i.val + 1) * f') P d →
  IsAutomorphicBoundedAlongSubgroup g F → IsSmallerCompactInvariant u F → IsSmallerCompactInvariant u' F → gv u g = 1 → gv u' g = 1 → Pure ⟨m, h0, φ, hφ⟩ → Sat u φ β → Sat u' φ β' → (0 : ℂ) ∉ β → (0 : ℂ) ∉ β' → ∀ a b : ℝ,
  bd (fun h => peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P F (uh h * g) * φ h) a b =
    (√(p : ℝ) ^ d : ℂ)⁻¹ * MvPolynomial.eval (Sum.elim (fun i : Fin m => β.esymm (i.val + 1)) fun i : Fin m => β'.esymm (i.val + 1)) P *
    bd (fun h => F (uh h * g) * φ h) (a + d * Real.log p) (b + d * Real.log p)
def TranslateSumsKeepGrowth : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S S' : Finset (Pl k)) (μ : G k (m + 1) →₀ ℂ) (c : k) (F : G k (m + 1) → ℂ), S' ⊆ S → IsSupportedOnEmbeddedSubgroup S' μ → Continuous F →
  (∀ r, HasModerateGrowthOfOrder r F → SmW r F → HasModerateGrowthOfOrder r (act μ F) ∧ SmW r (act μ F)) ∧ (IsInvariantRationalUnipotentFromRow (m + 1) F → IsInvariantRationalUnipotentFromRow (m + 1) (act μ F)) ∧
  ((∀ z, ∃ w : ℂ, ∀ g, F (blockScalarDiagonal (m + 1) z * g) = w * F g) → ∀ z, ∃ w : ℂ, ∀ g, act μ F (blockScalarDiagonal (m + 1) z * g) = w * act μ F g) ∧
  (∀ u ∉ S', ∀ a, Sat u F a → Sat u (act μ F) a) ∧ (∀ u ∉ S', IsSmallerCompactInvariant u F → IsSmallerCompactInvariant u (act μ F)) ∧ (ColumnMeansVanishOn c (CentreMirabolicLocus S) F → ColumnMeansVanishOn c (CentreMirabolicLocus S) (act μ F)) ∧ (VanishesForLargeDet S F → VanishesForLargeDet S (act μ F)) ∧
  (∀ x : G k (m + 1), (∀ u ∈ S', gv u x = 1) → ∀ w : ℂ, (∀ g, F (g * x) = w * F g) → ∀ g, act μ F (g * x) = w * act μ F g) ∧
  ∀ u₁, (∀ g, (∃ h, gv u₁ g = up m.le_succ h) → mU F g = 0) → ∀ g, (∃ h, gv u₁ g = up m.le_succ h) → mU (act μ F) g = 0
def TranslateSumOnSetLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (μ : G k n →₀ ℂ), IsModulus₂ S M → (∀ y ∈ μ.support, IsTrivialOffPlaces S y) →
  ∃ M₃, IsModulus₂ S M₃ ∧ (∀ u ∈ S, ‖pv u M₃.val‖ < 1) ∧ ∀ Φ : G k n → ℂ, Lev Set.univ M Φ → Lev Set.univ M₃ (act μ Φ)
def UniversalHeckePolynomialExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (u₁ : Pl k) ϖ (a : Multiset ℂ), Unif u₁ ϖ → (0 : ℂ) ∉ a → ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ F : G k (m + 1) → ℂ, Continuous F → IsInvariantRationalUnipotentFromRow (m + 1) F → Sat u₁ F a →
  ∀ g, (∃ h, gv u₁ g = up m.le_succ h) → mU (fun x => Q.sum fun j e => e * F (x * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ⁻¹ ^ j)))) g = 0

end GeneralLinearForms.EigenvectorFromZeros
