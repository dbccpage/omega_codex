import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement

open NumberField Filter Complex RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrderOfZeroReindexing
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def reidx {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι ι' : Type} [Fintype ι] [Fintype ι'] (A : UniformInfinitePlaces k 𝕜 ι) (e : ι ≃ ι') : UniformInfinitePlaces k 𝕜 ι' where
  E :=
    { toFun := fun x b => A.E x (e.symm b)
      invFun := fun g => A.E.symm fun a => g (e a)
      left_inv := fun x => by simp
      right_inv := fun g => by funext b; simp
      map_mul' := fun x y => by funext b; simp
      map_add' := fun x y => by funext b; simp }
  cont := continuous_pi fun b => (continuous_apply (e.symm b)).comp A.cont
  conti := A.conti.comp (continuous_pi fun a => continuous_apply (e a))
  psi := fun x => by
    rw [A.psi x]
    exact (Equiv.prod_comp e.symm fun i => ek (A.E x i)).symm
  nrm := fun x => by
    rw [A.nrm x]
    exact (Equiv.prod_comp e.symm fun i => md (A.E x i)).symm

theorem main : TotallyComplexArchimedeanIdentification → FieldWithSingleComplexPlace := by
  intro hC
  let K := CyclotomicField 4 ℚ
  haveI : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  haveI : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have h0 : InfinitePlace.nrRealPlaces K = 0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) K (by norm_num)
  haveI : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.1 h0
  have h1 : InfinitePlace.nrComplexPlaces K = 1 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two (n := 4) K]; decide
  have hc : Fintype.card (InfinitePlace K) = Fintype.card Unit := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h0, h1, Fintype.card_unit]
  obtain ⟨A, _⟩ := hC K
  exact ⟨K, inferInstance, inferInstance, ⟨reidx A (Fintype.equivOfCardEq hc)⟩⟩

end GeneralLinearForms.Proofs₂.OrderOfZeroReindexing
