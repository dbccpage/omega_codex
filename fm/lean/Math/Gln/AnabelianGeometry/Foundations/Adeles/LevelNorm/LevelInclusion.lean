import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.PlaceBelow

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

section
variable {p : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {ps : primeToPTower k L A p ≃+* primeToPTower k L A p} [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)]
  (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)) (N : Subgroup (primeToPGaloisGroup k L A p)) (j m : ℕ)

theorem levH_le : V.levelSubgroup₃ N (j * m) ≤ V.levelSubgroup₃ N j := by
  refine Subgroup.closure_mono (fun t ht => ?_)
  obtain ⟨h1, h2⟩ := ht
  exact ⟨h1, dvd_trans (by exact_mod_cast Dvd.intro m rfl) h2⟩

theorem levelFixedField_le_mul : levelFixedField₂ ps V N j ≤ levelFixedField₂ ps V N (j * m) := by
  intro t ht s hs
  obtain ⟨h, hh, hs'⟩ := hs
  exact ht s ⟨h, levH_le V N j m hh, hs'⟩

def levelFieldInclusion : levelFixedField₂ ps V N j →+* levelFixedField₂ ps V N (j * m) :=
  Subfield.inclusion (levelFixedField_le_mul V N j m)

theorem levelFieldInclusion_val (a : levelFixedField₂ ps V N j) :
    (levelFieldInclusion (ps := ps) V N j m a).1 = a.1 :=
  RingHom.codRestrict_apply _ _ _ a

end

end G
end PadicSections
