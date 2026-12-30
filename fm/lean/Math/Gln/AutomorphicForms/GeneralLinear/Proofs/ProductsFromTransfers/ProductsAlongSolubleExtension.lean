import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductsAlongSolubleExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : RecurrencesAndSeparation.St_cs → RecurrencesAndSeparation.St_sq → ProductsFromTransfers.St_tr → ProductsFromTransfers.St_tri → ProductsFromTransfers.St_gen → ProductsFromTransfers.St_9s := by
  intro hcs hsq htr htri hgen d hd hF k L _ _ _ _ _ hS hC T L' _ _ _ hcy
  letI a1 : Algebra k L' := ((algebraMap L L').comp (algebraMap k L)).toAlgebra
  haveI t1 : IsScalarTower k L L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨k', _, _, _, _, hSq, hS'⟩ := hsq d T k L L' hcy hS
  have hP' : ProductsExactOffLevelPlaces k' := hC T k' hSq.2.2.1
  refine hgen k' L' (htri d hd hF k' L' hS' hP') fun m hm => ?_
  haveI : NeZero m := ⟨hm⟩
  obtain ⟨K', _, _, _, hK'⟩ := (hcs L').1 m
  letI a2 : Algebra k' K' := ((algebraMap L' K').comp (algebraMap k' L')).toAlgebra
  haveI t2 : IsScalarTower k' L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨F', _, _, _, _, hSq2, hS2⟩ := hsq d {m} k' L' K' hK' hS'
  letI a3 : Algebra k F' := ((algebraMap k' F').comp (algebraMap k k')).toAlgebra
  haveI t3 : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := hSq.2.2.1
  haveI := hSq2.2.2.1
  have hc3 : IsCyclotomicExtension (T ∪ {m}) k F' :=
    IsCyclotomicExtension.trans T {m} k k' F' (algebraMap k' F').injective
  have hPF : ProductsExactOffLevelPlaces F' := hC _ F' hc3
  have hLK : StF L' K' := hF L' K' ((hcs L').2 d {m} K')
  exact ⟨F', inferInstance, inferInstance, K', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a2, hSq2, htri d hd hF F' K' hS2 hPF, hLK, htr k' L' K' (hF k' L' hS') hLK⟩

end GeneralLinearForms.Proofs₂.ProductsAlongSolubleExtension
