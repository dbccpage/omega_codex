import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.Defs
import Gln.AutomorphicForms.GeneralLinear.ClosedFamilies.Statement
import Gln.AutomorphicForms.GeneralLinear.PrimePowerSums.Statement
import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.HeckeLinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical ComplexConjugate NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.PrimePowerMeans

def St_i0 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)), LinearIndependent ℂ fun (x : ShiftedCuspidalTerm S) (p : PS S) => fn x.1 p.1
def St_j2 : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S) (c : C.B), Θ.Ok → Θ.Chr F →
  M1 S (fun p => if 2 ≤ (p.2 : ℕ) then ‖ps 1 (C.sys c) p‖₊ ^ 2 else 0) = 0
def St_nr : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S) (μ : (ℝ × C.B) →₀ ℂ), Θ.Ok → (∀ x ∈ μ.support, x.1 ≤ 0) →
  HasSimplePoleOnLogDerivSeries (Ici 1) S (fun p => ((‖μ.sum fun x a => a * (((Qp p ^ x.1 : ℝ) : ℂ) * ps 1 (C.sys x.2) p)‖ ^ 2 : ℝ) : ℂ)) ((μ.sum fun x a => if x.1 = 0 then ‖a‖ ^ 2 else 0 : ℝ) : ℂ)
def ShiftedCuspTraceIndependence : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)), ProductsExactOff S → LinearIndependent ℂ fun (x : ShiftedCuspidalTerm S) (v : {v : Pl F // v ∉ S}) => fn x.1 (v.1, 1)
def St_pi : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (b : Sys K) (v : Pl k) (i : ℕ), 0 < i →
  ((ind K b v).map (· ^ i)).sum = ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, if w.asIdeal.inertiaDeg (𝓞 k) ∣ i then (w.asIdeal.inertiaDeg (𝓞 k) : ℂ) * ((b w).map (· ^ (i / w.asIdeal.inertiaDeg (𝓞 k)))).sum else 0

end GeneralLinearForms.EisensteinSums
