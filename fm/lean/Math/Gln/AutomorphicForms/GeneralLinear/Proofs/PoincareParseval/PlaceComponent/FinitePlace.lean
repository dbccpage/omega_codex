import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_pcF
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

variable {k : Type} [Field k] [NumberField k]

def sv (v : Pl k) : v.adicCompletion k →ₙ+* Ad k where
  toFun := fun x => (0, RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) v x)
  map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
  map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
  map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
    refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same])

theorem main : AdelicAnalysis.St_bas → PoincareParseval.FinitePlaceFactorExists := by
  intro hB k _ _ v
  have B := hB k
  refine ⟨⟨sv v, pv v, (B.cont.2.2 v).2, (B.cont.2.2 v).1, fun x => (B.ev v x).2.1, fun x y => ?_⟩, fun x => rfl, fun n => ⟨rfl, rfl⟩, fun u hu x => (B.ev v x).2.2 u hu⟩
  show ev v x * y = ev v (x * pv v y)
  refine B.ext _ _ (by rw [map_mul, (B.ev _ _).1, (B.ev _ _).1, zero_mul]) fun w => ?_
  by_cases hw : w = v
  · subst hw; rw [map_mul, (B.ev _ _).2.1, (B.ev _ _).2.1]
  · rw [map_mul, (B.ev _ _).2.2 w hw, (B.ev _ _).2.2 w hw, zero_mul]

end GeneralLinearForms.Proofs₂.PoincareParseval_pcF
