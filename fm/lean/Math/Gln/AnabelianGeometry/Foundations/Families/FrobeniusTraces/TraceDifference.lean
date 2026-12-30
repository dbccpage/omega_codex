import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueDifference.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Matrix Polynomial

def CharacterGroupRingMap {k : Type} [Field k] (te : kˣ →* ℂˣ) : MonoidAlgebra ℤ kˣ →+ ℂ :=
  (MonoidAlgebra.lift ℤ ℂ kˣ ((Units.coeHom ℂ).comp te)).toAddMonoidHom

theorem characterGroupRingMap_single {k : Type} [Field k] (te : kˣ →* ℂˣ) (b : kˣ) (n : ℤ) :
    CharacterGroupRingMap te (MonoidAlgebra.single b n) = n * ((te b : ℂˣ) : ℂ) := by
  simp [CharacterGroupRingMap, MonoidAlgebra.lift_single]

theorem characterGroupRingMap_unitMultisetGroupRingSum {k : Type} [Field k] (te : kˣ →* ℂˣ) (B : Multiset kˣ) :
    CharacterGroupRingMap te (UnitMultisetGroupRingSum B) = (B.map fun b => ((te b : ℂˣ) : ℂ)).sum := by
  unfold UnitMultisetGroupRingSum
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  simp [characterGroupRingMap_single]

theorem teF_unit {k : Type} [Field k] (te : kˣ →* ℂˣ) (b : kˣ) :
    GreenBrauerCharacters.teF te (b : k) = ((te b : ℂˣ) : ℂ) := by
  unfold GreenBrauerCharacters.teF
  rw [dif_neg b.ne_zero]
  congr
  ext
  rfl

theorem tf_teF_eq_sum_of_charpoly {k G : Type} [Field k] [Group G] {m : ℕ}
    (U : G →* GeneralLinearGroup (Fin m) k) (te : kˣ →* ℂˣ) (g : G) (B : Multiset kˣ)
    (h : ((U g : GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k).charpoly =
      (B.map fun a => X - C (a : k)).prod) :
    GreenBrauerCharacters.tf (GreenBrauerCharacters.teF te) U g = (B.map fun b => ((te b : ℂˣ) : ℂ)).sum := by
  unfold GreenBrauerCharacters.tf
  rw [h]
  rw [roots_multiset_prod_X_sub_C]
  have hB : (do let a ← B; pure (a : k) : Multiset k) = B.map Units.val := by
    simp only [Multiset.bind_def, Multiset.pure_def]
    exact Multiset.bind_singleton B Units.val
  rw [hB, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  exact teF_unit te b

theorem trace_sub_trace_inv_eq_characterGroupRingMap {k G : Type} [Field k] [Group G] {m₁ m₂ : ℕ}
    (U₁ : G →* GeneralLinearGroup (Fin m₁) k) (U₂ : G →* GeneralLinearGroup (Fin m₂) k)
    (te : kˣ →* ℂˣ) (g : G) (B₁ B₂ : Multiset kˣ) (f : MonoidAlgebra ℤ kˣ)
    (h₁ : ((U₁ g⁻¹ : GeneralLinearGroup (Fin m₁) k) : Matrix (Fin m₁) (Fin m₁) k).charpoly =
      (B₁.map fun a => X - C (a : k)).prod)
    (h₂ : ((U₂ g⁻¹ : GeneralLinearGroup (Fin m₂) k) : Matrix (Fin m₂) (Fin m₂) k).charpoly =
      (B₂.map fun a => X - C (a : k)).prod)
    (hf : f = UnitMultisetGroupRingSum B₁ - UnitMultisetGroupRingSum B₂) :
    GreenBrauerCharacters.tf (GreenBrauerCharacters.teF te) U₁ g⁻¹ - GreenBrauerCharacters.tf (GreenBrauerCharacters.teF te) U₂ g⁻¹ = CharacterGroupRingMap te f := by
  rw [tf_teF_eq_sum_of_charpoly U₁ te _ B₁ h₁, tf_teF_eq_sum_of_charpoly U₂ te _ B₂ h₂, hf, map_sub,
    characterGroupRingMap_unitMultisetGroupRingSum, characterGroupRingMap_unitMultisetGroupRingSum]

end HR
end G
end PadicSections
