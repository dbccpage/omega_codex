import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.BoxMeans
import Gln.AutomorphicForms.GeneralLinear.Background.LevelAtFiniteSet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def IsBoundedAutomorphicScalarFixed (F : G k n → ℂ) : Prop := Continuous F ∧ (∃ B, ∀ g, ‖F g‖ ≤ B) ∧ IsInvariantRationalUnipotentFromRow n F ∧ IsPositiveScalarInvariant F
def wj (j : GL (Fin n) ℝ →* G k n) (w : List (Fin n × Fin n)) (F : G k n → ℂ) (g : G k n) : ℂ := wd w (fun x => F (g * j x)) 1
def HasBoundedAutomorphicDerivatives (j : GL (Fin n) ℝ →* G k n) (F : G k n → ℂ) : Prop := SmoothAt j F ∧ ∀ w, IsBoundedAutomorphicScalarFixed (wj j w F)
def IsBoundedSumZero (C : ℝ) (l : Multiset ℂ) : Prop := l.sum = 0 ∧ ∀ z ∈ l, ‖z‖ ≤ C
variable [AdeleTopologyProperties k]
def ip (F F' : G k n → ℂ) : ℂ := ∫ g, F g * conj (F' g) ∂mu0 k n
def n2 (F : G k n → ℂ) : ℝ := ∫ g, ‖F g‖ ^ 2 ∂mu0 k n
end

def ColumnDeterminantCoefficients₂ : Prop := ∀ (R : Type) [Ring R] [Algebra ℂ R] (n : ℕ) (E A : Fin n → Fin n → R),
  (∀ a b, A a b = E a b + if a = b then algebraMap ℂ R (((n : ℂ) - 1) / 2 - b.val) else 0) → ∃ T : ℕ → R,
    (∀ u : ℂ, capelliDeterminant E u = ∑ i ∈ Finset.range (n + 1), u ^ (n - i) • T i) ∧ T 0 = 1 ∧ T 1 = ∑ a, A a a ∧
    T 2 = ∑ a, ∑ b with a < b, (A a a * A b b - A b a * A a b)
def CasimirEigenvalueFormula : Prop := ∀ n : ℕ, ∃ (c : Fin n → ℝ) (r : ℝ), ∀ (f : GL (Fin n) ℝ → ℂ) l, InfAt (MonoidHom.id _) f l → ∀ x,
  ∑ a, wd [(a, a)] f x = l.sum * f x ∧ ∑ a, ∑ b with a < b, (wd [(a, a), (b, b)] f x - wd [(b, a), (a, b)] f x) +
    ∑ a, c a * wd [(a, a)] f x = (l.esymm 2 - r) * f x
def St_so : Prop := ∀ (n : ℕ) (f : GL (Fin n) ℝ → ℂ), IsSmoothOnRealGroup f → (IsSpecialOrthogonalInvariant (MonoidHom.id _) f → ∀ a b, wd [(a, b)] f = wd [(b, a)] f) ∧
  ((∀ x, ∑ a, wd [(a, a)] f x = 0) → ∀ (x y : GL (Fin n) ℝ) (t : ℝ), 0 < t → y.val = t • 1 → f (x * y) = f x)
def St_dec : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ), ∃ e : ∀ τ : k →+* ℂ, (InfinitePlace.mk τ).Completion ≃+* ℝ,
  ∀ g : G k n, (∀ v, gv v g = 1) → g = (Finset.univ.toList.map fun τ => infinitePlaceEmbedding _ (e τ) (gr τ g)).prod
def RealPlaceIntegrationByParts : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (u w : G k n → ℂ), 0 < n → HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) u →
  (∀ p, HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) (wj (infinitePlaceEmbedding _ e) [p] u) ∧ ∀ q, wj (infinitePlaceEmbedding _ e) [q] (wj (infinitePlaceEmbedding _ e) [p] u) = wj (infinitePlaceEmbedding _ e) [q, p] u) ∧
  (HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) w → ∀ p, ip (wj (infinitePlaceEmbedding _ e) [p] u) w = -ip u (wj (infinitePlaceEmbedding _ e) [p] w))
def SphericalEnergyEstimate : Prop := ∀ (n : ℕ) (C : ℝ), 0 < n → ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (u : G k n → ℂ) l,
  HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) u → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) u → InfAt (infinitePlaceEmbedding _ e) u l → IsBoundedSumZero C l → ∀ p, n2 (wj (infinitePlaceEmbedding _ e) [p] u) ≤ A * n2 u
def TranslationLipschitzSquareNorm : Prop := ∀ n : ℕ, 0 < n → ∃ c δ₀ : ℝ, 0 ≤ c ∧ 0 < δ₀ ∧ ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (u : G k n → ℂ) (B δ : ℝ)
  (h : GL (Fin n) ℝ), HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) u → (∀ p, n2 (wj (infinitePlaceEmbedding _ e) [p] u) ≤ B) → δ ≤ δ₀ → (∀ a b, |(h.val - 1) a b| ≤ δ) →
    n2 (fun g => u (g * infinitePlaceEmbedding _ e h) - u g) ≤ c * δ ^ 2 * B
def ExistsBumpNearIdentityMatrix : Prop := ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ β : Mx n ℝ → ℝ, Cpt (fun x => (β x : ℂ)) ∧ ContDiff ℝ (⊤ : ℕ∞) β ∧ (∀ x, 0 ≤ β x) ∧
  ∫ x, β x ∂muM volume n n = 1 ∧ (∀ x, β x ≠ 0 → ∀ a b, |(of x - 1) a b| ≤ δ) ∧
  ∀ o : Matrix (Fin n) (Fin n) ℝ, o * oᵀ = 1 → ∀ x, β (of.symm (oᵀ * of x * o)) = β x
def RealConvolutionSobolevSmoothing : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (Φ Φ' : G k n → ℂ) β, IsBoundedAutomorphicScalarFixed Φ → Cpt β → ContDiff ℝ (⊤ : ℕ∞) β → Cnv volume (infinitePlaceEmbedding _ e) β Φ Φ' → HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) Φ'
def SphericalFormApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (φ : G k n → ℂ) l, IsBoundedAutomorphicScalarFixed φ → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) φ → InfAt (infinitePlaceEmbedding _ e) φ l → ∃ (u : ℕ → G k n → ℂ) (B : ℝ),
  (∀ i, HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) (u i) ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) (u i) ∧ InfAt (infinitePlaceEmbedding _ e) (u i) l ∧ ∀ g, ‖u i g‖ ≤ B) ∧ ∀ g, Tendsto (u · g) atTop (𝓝 (φ g))
def St_lip : Prop := ∀ (n : ℕ) (C : ℝ), 0 < n → ∃ c δ₀ : ℝ, 0 ≤ c ∧ 0 < δ₀ ∧ ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (φ : G k n → ℂ) l (δ : ℝ)
  (h : GL (Fin n) ℝ), IsBoundedAutomorphicScalarFixed φ → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) φ → InfAt (infinitePlaceEmbedding _ e) φ l → IsBoundedSumZero C l → δ ≤ δ₀ → (∀ a b, |(h.val - 1) a b| ≤ δ) →
    n2 (fun g => φ (g * infinitePlaceEmbedding _ e h) - φ g) ≤ c * δ ^ 2 * n2 φ
def St_near : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) M (C : ℝ), 0 < n → ∃ U ∈ 𝓝 (1 : G k n), ∀ (φ : G k n → ℂ) (l : (k →+* ℂ) → Multiset ℂ), IsBoundedAutomorphicScalarFixed φ →
  Lev Set.univ M φ → (∀ (w : InfinitePlace k) (e : w.Completion ≃+* ℝ), IsSpecialOrthogonalInvariant (infinitePlaceEmbedding w e) φ) → (∀ τ, HasInfinitesimalCharacter τ φ (l τ) ∧ IsBoundedSumZero C (l τ)) →
    ∀ y ∈ U, n2 (fun g => φ (g * y) - φ g) ≤ n2 φ
def St_half : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) M (α : G k n → ℝ), 0 < n → Ker M α → ∃ c : ℝ, 0 < c ∧ ∀ φ : G k n → ℂ, IsBoundedAutomorphicScalarFixed φ → IsCuspidalFunction₂ φ →
  (∀ y, α y ≠ 0 → n2 (fun g => φ (g * y) - φ g) ≤ n2 φ) → c * n2 φ ≤ n2 (cv α φ)
def St_orth : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (φ ψ : G k n → ℂ) v a b, 0 < n → IsBoundedAutomorphicScalarFixed φ → IsBoundedAutomorphicScalarFixed ψ → Sat v φ a → Sat v ψ b → a ≠ b → ip φ ψ = 0
def OrthogonalCuspidalFamilyCardBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) M (α : G k n → ℝ) (c : ℝ), 0 < n → Ker M α → 0 < c → ∃ N : ℕ, ∀ (ι : Type) (s : Finset ι)
  (φ : ι → G k n → ℂ), (∀ i ∈ s, IsBoundedAutomorphicScalarFixed (φ i) ∧ IsCuspidalFunction₂ (φ i) ∧ φ i ≠ 0 ∧ c * n2 (φ i) ≤ n2 (cv α (φ i))) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip (φ i) (φ j) = 0) → s.card ≤ N

end GeneralLinearForms.GodementJacquet
