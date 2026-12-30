import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros
import Gln.AutomorphicForms.GeneralLinear.Background.ExponentsIndependentOfPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def IsWhittakerExponentBound (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (E : ℝ) : Prop := ∀ (f : Form k) (δ : ℝ) (u : Pl k) α, Bdd f δ → Ray u f α → ht u α ≤ δ + E
def HasFunctionWithParameters {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (c : k) (S : Finset (Pl k)) (n : ℕ) (a : Sys k) : Prop := ∃ Φ : G k n → ℂ, AA c S a Φ

def SatakeModulusExponentNonneg : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k) (δ : ℝ), Bdd f δ → 0 ≤ δ
def St_r1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) α, f.n = 1 → Ray v f α → ht v α ≤ 0
def St_full : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (τ : Form k) b, Eigen τ → Sat v τ.φ b → b.Nodup → ∃ β : List ℂ, (β : Multiset ℂ) = b ∧ HasIwahoriExponents v τ β
def St_ex : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (d τ : Form k) (W : RealIsobaricSum k) b α', Ray v d α' → Sat v τ.φ b → b.Nodup → (∀ z ∈ b, ‖z‖ = 1) → IsWeakProduct d τ W →
  ∀ β ∈ b, ∃ i, Ray v (W.f i) (α' * β * (q v ^ W.x i : ℝ))
def UnitarySatakeOfExactProducts : Prop := ∀ (k : Type) [Field k] [NumberField k] (τ : Form k) (S' : Finset (Pl k)) b, ProductsExactOff S' → τ.IsTemperedAtAlmostAllPlaces → Par τ S' b → ∀ v ∉ S', ∀ z ∈ b v, ‖z‖ = 1
def TemperedWeakProductHasNoShifts : Prop := ∀ (k : Type) [Field k] [NumberField k] (d τ : Form k) (W : RealIsobaricSum k), τ.IsTemperedAtAlmostAllPlaces → IsWeakProduct d τ W → ∀ i, W.x i = 0
def RankinSelbergPairContinuation : Prop := ∀ (k : Type) [Field k] [NumberField k] (f g : Form k) (S : Finset (Pl k)) a b, Par f S a → Par g S b → ∃ (H : ℂ → ℂ) (u : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} ∧
  IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) fun s => H s / (s - 1 - u * I)
def ExponentAgainstUnshiftedIsobaric : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (c : Form k) α (W : RealIsobaricSum k) (T : Finset (Pl k)) a (e : Sys k) (R : Set ℂ), Par c T a → (∀ u ∉ T, W.HasIsobaricSatakeParameters u (e u)) → (∀ i, W.x i = 0) →
  Ray v c α → (∀ ρ ∈ R, ∃ i, Ray v (W.f i) ρ) → ∀ S₁ : Finset (Pl k), ∃ S ⊇ S₁, ∃ (H : ℂ → ℂ) (π : ℂ[X]), T ⊆ S ∧ DifferentiableOn ℂ H {s | 0 < s.re} ∧
    IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (e w))) (fun s => H s / π.eval s) ∧ ∀ s : ℂ, ∀ ρ ∈ R, α * ρ * qs v s = 1 → π.eval s ≠ 0 ∧ H s = 0
def St_nz : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k), (∀ S : Finset (Pl k), LevelPlaces S → ProductsExactOff S) → ∀ (c d : Form k) α α' (S₀ : Finset (Pl k)) a b m, Par c S₀ a → Par d S₀ b →
  Ray v c α → Ray v d α' → Nzr v (fun w => ten (a w) (b w)) m (α * α')
def ShiftedCuspFormParametersRealized : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) a (c : k) (x : ℝ), Par f S a → IsUnramifiedCharacterOff c S → HasFunctionWithParameters c S f.n fun u => (a u).map (· * ((q u ^ (-x) : ℝ) : ℂ))
def IsobaricSumParametersRealized : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (Y : RealIsobaricSum k) (S : Finset (Pl k)) a (c : k), 0 < Y.r → S.Nonempty → (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (a u)) → IsUnramifiedCharacterOff c S → HasFunctionWithParameters c S Y.rank a
def St_dbl : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k], (∀ S : Finset (Pl k), LevelPlaces S → ProductsExactOff S) → 1 < Module.finrank ℚ k → ∀ E : ℝ, 0 ≤ E → IsWhittakerExponentBound k E →
  ∀ (v : Pl k) (c : Form k) (δ : ℝ) α, 2 ≤ c.n → Bdd c δ → Ray v c α → 2 * (ht v α - δ) ≤ E

end GeneralLinearForms.WhittakerExponentBound
