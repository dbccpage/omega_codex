import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.UnitsModuloDivisor
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AutomorphicFunction
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finite_unitIdeles_quot_of_finite_residue {f : B.HDiv ka K} (hf : 0 ≤ f) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hres : ∀ w : B.HPlace ka K, Finite (PlaceResidueField ka K w)) :
    Finite (UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) := by
  have := finite_divisorQuotientRing f hu hres
  have : Finite (divisorQuotientRing f)ˣ := Finite.of_injective _ Units.val_injective
  rw [← ker_unitIdeleReduction hf hu]
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective _ (unitIdeleReduction_surjective hf)).symm.toEquiv

theorem res_of_base [Finite ka] (hB : FunctionFieldBasicProperties ka K) (w : B.HPlace ka K) : Finite (PlaceResidueField ka K w) :=
  Nat.finite_of_card_ne_zero (by rw [(hB.2.2.2.2.2.2.1 w).2]; exact pow_ne_zero _ Nat.card_pos.ne')

theorem finite_unitIdeles_quot_of_baseP [Finite ka] (hB : FunctionFieldBasicProperties ka K) {f : B.HDiv ka K} (hf : 0 ≤ f) :
    Finite (UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) :=
  finite_unitIdeles_quot_of_finite_residue hf hB.1 (res_of_base hB)

theorem of_okZ {l : ℕ} [Fact l.Prime] {d : AD l ka K} {Z : Finset (B.HPlace ka K)}
    {t : B.HPlace ka K → EllAdicAlgClosure l} (hok : OkZ d Z t) {f : B.HDiv ka K} (hf : 0 ≤ f) :
    Finite (UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) := by
  have : Finite ka := hok.2.2.2.1
  exact finite_unitIdeles_quot_of_baseP (base_holds ka K hok.2.2.2.2.2.1.1) hf

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
