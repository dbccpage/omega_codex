import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Model
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.BothDirections
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.TotallyComplexDescent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.RealPlaceAutomorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.SolubleExtensions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.Local (lr)
open GeneralLinearForms.GoodFieldModel (GoodField)
open Module (finrank)
namespace Down
variable {k : Type} [Field k] [NumberField k]

theorem image (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (p : (finrank k K).Prime) :
    ∃ K' : IntermediateField k (AlgebraicClosure k), IsAbelianGalois k K' ∧ FiniteDimensional k K' ∧ Nonempty (K →ₐ[k] K') := by
  have := Fact.mk p
  have : IsCyclic Gal(K/k) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank k K)
  have := IsAbelianGalois.of_isCyclic k K
  have e : K ≃ₐ[k] _ := AlgEquiv.ofInjectiveField (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k)
  exact ⟨AlgHom.fieldRange _, .of_algHom e.symm.toAlgHom, e.toLinearEquiv.finiteDimensional, ⟨e.toAlgHom⟩⟩

theorem compositum (K E : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K] [Field E] [NumberField E] [Algebra k E] [IsGalois k E]
    (p : (finrank k K).Prime) (p' : (finrank k E).Prime) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Algebra E L), IsAbelianGalois K L ∧ IsAbelianGalois E L := by
  obtain ⟨K', _, _, ⟨f⟩⟩ := image K p
  obtain ⟨E', _, _, ⟨g⟩⟩ := image E p'
  let f' := (IntermediateField.inclusion (le_sup_left (b := E'))).comp f
  let g' := (IntermediateField.inclusion (le_sup_right (a := K'))).comp g
  let := f'.toRingHom.toAlgebra
  let := g'.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' f'.comp_algebraMap.symm
  have := IsScalarTower.of_algebraMap_eq' g'.comp_algebraMap.symm
  exact ⟨↥(K' ⊔ E'), _, .of_module_finite k _, _, _, .tower_top k K _, .tower_top k E _⟩
end Down

theorem s_down [Footing] : St_down := by
  intro core cy k K _ _ _ _ _ _ p g
  obtain ⟨Z⟩ := s_scene core
  by_cases cx : IsTotallyComplex k
  · exact s_complex Z k K p cx g
  refine s_swap Z k K p g (.inr (s_real Z k cx fun E _ _ _ two cE => ?_))
  have := RealField.galois two
  obtain ⟨L, _, _, _, _, _, _⟩ := Down.compositum K E p (two ▸ Nat.prime_two)
  exact End.down (K := L) (fun F M _ _ _ _ _ _ q ⟨_⟩ => s_complex Z F M q (isTotallyComplex_of_algebra E F)) inferInstance (End.up cy inferInstance g)

end GeneralLinearForms.OneLevel
