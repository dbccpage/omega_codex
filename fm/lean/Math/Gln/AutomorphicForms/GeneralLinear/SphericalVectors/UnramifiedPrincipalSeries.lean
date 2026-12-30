import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector
import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}
def Sph (β : Fin n → ℂ) : GL (Fin n) (v.adicCompletion k) → ℂ := Classical.epsilon fun F => IsInducedOfLevel v (List.ofFn β) 1 F ∧ F 1 = 1
def SphericalWhittakerValue (c : k) (β : Fin n → ℂ) : ℂ := PrincipalSeriesWhittakerFunction v c (Sph v β) 1
def GsD (c : k) (μ : Measure (v.adicCompletion k)) (d : ℤ) : Prop := ∀ l : ℤ, ∫ y in {y : v.adicCompletion k | ‖y‖ = (q v : ℝ) ^ l}, conj (psi (algebraMap k _ c * ev v y⁻¹)) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ = if d ≤ l then 1 - 1 / (q v : ℂ) else if l + 1 = d then -1 / (q v : ℂ) else 0
end

def UnramifiedLocalAdditiveCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (c : k), IsUnramifiedCharacterOff c {v}ᶜ → Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) 1
def UnramifiedGaussShellIntegrals : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (c : k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], M1 v μ → IsUnramifiedCharacterOff c {v}ᶜ → GsD v c μ 0
def IntertwinerAdjacentEntries : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (d : ℤ), M1 v μ → c ≠ 0 → GsD v c μ d → ∀ (A C : List ℂ) (a b : ℂ),
  (A ++ a :: b :: C).length = n → (0 : ℂ) ∉ A ++ a :: b :: C → ∃ (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ), t ≠ 0 ∧ IsInducedOfLevel v (A ++ a :: b :: C) t F ∧ PrincipalSeriesWhittakerFunction v c F 1 ≠ 0 ∧
    PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) F) 1 = (a / b) ^ d * (1 - b / ((q v : ℂ) * a)) * PrincipalSeriesWhittakerFunction v c F 1
def IntertwinerUnramifiedCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], M1 v μ → IsUnramifiedCharacterOff c {v}ᶜ → ∀ (A C : List ℂ) (a b : ℂ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ),
  (A ++ a :: b :: C).length = n → (0 : ℂ) ∉ A ++ a :: b :: C → t ≠ 0 → IsInducedOfLevel v (A ++ a :: b :: C) t F → ∀ g, PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) F) g = (1 - b / ((q v : ℂ) * a)) * PrincipalSeriesWhittakerFunction v c F g
def St_S : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ), IsLaurentInducedFamily v 1 (Sph v (n := n)) ∧ (∀ β ∈ Tor n, Sph v β 1 = 1) ∧ ∀ β ∈ Tor n, ∀ F, IsInducedOfLevel v (List.ofFn β) 1 F → F = F 1 • Sph v β
def IntertwinerSphericalValueAtOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], M1 v μ → ∀ β ∈ Tor n, ∀ a b : Fin n, a.val + 1 = b.val →
  NormalisedIntertwiningOperator v μ a.val (β a / β b) (Sph v β) 1 = 1 - β a / ((q v : ℂ) * β b)
def IntertwinerSphericalVector : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], M1 v μ → ∀ β ∈ Tor n, ∀ a b : Fin n, a.val + 1 = b.val →
  NormalisedIntertwiningOperator v μ a.val (β a / β b) (Sph v β) = (1 - β a / ((q v : ℂ) * β b)) • Sph v (β ∘ Equiv.swap a b)
def SphericalWhittakerFunctionalEquation : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k), IsUnramifiedCharacterOff c {v}ᶜ → TorusSwapFunctionalEquation (n := n) (q v : ℂ) (SphericalWhittakerValue v c)
def St_cone : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (y y' κ : GL (Fin n) (v.adicCompletion k)) (t : Fin n → (v.adicCompletion k)ˣ), Uni y → Uni y' → κ ∈ KO v n → wl n * y = y' * dg t * κ →
  (∀ m : ℕ, 1 ≤ ‖∏ i : Fin n with m ≤ i.val, (t i).val‖) ∧ ((∀ m : ℕ, ‖∏ i : Fin n with m ≤ i.val, (t i).val‖ = 1) → ∀ a b, ‖y.val a b‖ ≤ 1)
def SphericalWhittakerConstantTerm : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k), IsUnramifiedCharacterOff c {v}ᶜ → ∃ K₀ : ℂ, K₀ ≠ 0 ∧ HasConeMonomialExpansion n (SphericalWhittakerValue v c) K₀
def St_cs : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k), IsUnramifiedCharacterOff c {v}ᶜ → ∃ K₀ : ℂ, K₀ ≠ 0 ∧ ∀ β ∈ Tor n, SphericalWhittakerValue v c β = K₀ * PositiveRootProduct (q v : ℂ) β
def St_heS : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n i : ℕ) (ϖ : (v.adicCompletion k)ˣ), Unif v ϖ → i ≤ n → ∀ β ∈ Tor n, ∀ g,
  ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n), Sph v β (g * h.out) = (√(q v) : ℂ) ^ (i * (n - i)) * (Finset.univ.val.map β).esymm i * Sph v β g

end GeneralLinearForms.SphericalVectors
