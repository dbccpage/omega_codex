import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CofinalTensorProducts
import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.RealComponent
import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis

section
variable {k : Type} [Field k] [NumberField k]
def RankinSelbergSquareSummable (S : Finset (Pl k)) (a : Sys k) : Prop := ∀ s : ℝ, 1 < s → Summable fun p : PlaceExponentPair k => ‖lw S (fun p => ps 1 a p * conj (ps 1 a p)) p‖ * Qp p ^ (-s)
def AtT [IsTotallyReal k] (t : (k →+* ℂ) → ℝ) (χ : (Ad k)ˣ →* ℂ) : Prop := ∀ a : (Ad k)ˣ, (∀ v, pv v a.val = 1) →
  χ a = exp (I * ∑ τ, t τ * Real.log |grA τ a.val|)
end

def St_sq : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a : Sys k), satakeSystemTheory.Cusp S a → RankinSelbergSquareSummable S a
def CuspidalSumHasNoShift : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (m : Multiset (ℝ × Sys k)), (∀ x ∈ m, satakeSystemTheory.Cusp S x.2) → RankinSelbergSquareSummable S (IsobaricUniqueness.ev m) →
  (∀ v ∉ S, ‖(IsobaricUniqueness.ev m v).prod‖ = 1) → ∀ x ∈ m, x.1 = 0
def St_hk0 : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], ∃ t : (k →+* ℂ) → ℝ, Function.Injective t ∧ ∀ u : (𝓞 k)ˣ, ∃ n : ℤ,
  ∑ τ, t τ * Real.log ‖τ ((u : 𝓞 k) : k)‖ = 2 * Real.pi * n
def ExistsUnramifiedHeckeCharacters : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], ∃ t : (k →+* ℂ) → ℝ, Function.Injective t ∧ ∀ N : ℕ, ∃ (χ : (Ad k)ˣ →* ℂ) (κ : Pl k → ℂ), IsChar χ ∧
  AtT (fun τ => N * t τ) χ ∧ ∀ v, IsUnramifiedWithValueAt χ v (κ v)
def ImaginaryShiftsSeparateMultisets : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℝ) (A B : ι → Multiset ℂ), Function.Injective t →
  (∀ N : ℕ, ∑ τ, (A τ).map (· + I * ((N : ℝ) * t τ : ℝ)) = ∑ τ, (B τ).map (· + I * ((N : ℝ) * t τ : ℝ))) → A = B

end GeneralLinearForms.GodementJacquet
