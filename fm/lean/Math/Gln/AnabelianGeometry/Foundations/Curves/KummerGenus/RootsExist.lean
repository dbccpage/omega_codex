import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.RootStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B

theorem hasDivisibleDivisor_of_eq {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M]
    [Algebra L M] (l : ℕ) (E N : IntermediateField L M) (h : E = N) (f : Nˣ)
    (hd : HasDivisibleDivisor (k₁ := k₁) l N f) :
    ∃ f' : Eˣ, ((f' : E) : M) = ((f : N) : M) ∧ HasDivisibleDivisor (k₁ := k₁) l E f' := by
  subst h
  exact ⟨f, rfl, hd⟩

theorem existsKummerRootsInTower_holds : ExistsKummerRootsInTower := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN f hd
  have := hN
  have hgal := GenBCResConj.isGalois_proEllTower k₁ L A l (Set.range S)
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hbase : twBase k₁ L A l := ⟨‹IsAlgClosed k₁›, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k₁) l hl hlk
  have hopen : IsOpen ((grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) :
      Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := IntermediateField.fixingSubgroup_isOpen N
  have hK := towerKummerTheory_holds k₁ L A l (Set.range S) hbase z hz (grdOneH N) hopen 1
  have hE : IntermediateField.fixedField (grdOneH N) = N :=
    InfiniteGalois.fixedField_fixingSubgroup N
  obtain ⟨f', hf', hd'⟩ := hasDivisibleDivisor_of_eq (k₁ := k₁) l _ N hE f hd
  obtain ⟨D, hD, hDl⟩ := hd'
  let _ := layerConstantAlgebra (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
  have hmem : f' ∈ twUSet k₁ (towerLayerField (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))))
      (layerPlaces₂ (grdOneH N : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))) (l ^ 1) :=
    ⟨D, hD, fun V _ => by rw [pow_one]; exact hDl V⟩
  obtain ⟨y, hy⟩ := hK.1 f' hmem
  refine ⟨y, ?_⟩
  rw [pow_one] at hy
  rw [hy, hf']

end G
end PadicSections
