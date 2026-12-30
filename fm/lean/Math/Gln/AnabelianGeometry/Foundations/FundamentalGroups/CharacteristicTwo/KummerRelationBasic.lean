import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerPlaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerKummerRelProperties_prim {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {z : ℕ → k} (hz : isCompatiblePrimitiveRoots l z) (a : ℕ) :
    IsPrimitiveRoot (proLTowerConstant k L A l (z a)) (l ^ a) :=
  (hz a).1.map_of_injective (RingHom.injective ((algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)))

theorem layerKummerRelProperties_fix {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {z : ℕ → k} (hz : isCompatiblePrimitiveRoots l z) (g : fullTowerGaloisGroup k L A l) (y : maximalProLExtension k L A l)
    (hl : l.Prime) (hy : y ^ l = 1) : g y = y := by
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hp := layerKummerRelProperties_prim (k := k) (L := L) (A := A) hz 1
  rw [pow_one] at hp
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one hy
  rw [← hi, map_pow]
  congr 1
  exact g.commutes _

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem layerKummerRelProperties_one (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) {z : ℕ → k} {z' : ℕ → k'}
    (hz : isCompatiblePrimitiveRoots l z) (hz' : isCompatiblePrimitiveRoots l z') (hl : l.Prime) (S : Subgroup (fullTowerGaloisGroup k L A l))
    (c : maximalProLExtension k' L' A' l) (hc : c ∈ fixedLayer (partnerSubgroup₂ al S)) (hc0 : c ≠ 0) :
    TowerKummerRelation al z z' S 1 1 (c ^ l) := by
  refine ⟨one_ne_zero, pow_ne_zero _ hc0, ?_⟩
  intro g hg y y' hy hy' i hgi
  rw [pow_one] at hy hy'
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hy; exact zero_ne_one hy
  have hgy : g y = y := layerKummerRelProperties_fix hz g y hl hy
  have hzi : proLTowerConstant k L A l (z 1) ^ i = 1 := by
    rw [hgy] at hgi
    have : (proLTowerConstant k L A l (z 1) ^ i - 1) * y = 0 := by rw [sub_mul, ← hgi]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hy0
  have hdvd : l ^ 1 ∣ i := ((layerKummerRelProperties_prim (k := k) (L := L) (A := A) hz 1).pow_eq_one_iff_dvd i).1 hzi
  have hz'i : proLTowerConstant k' L' A' l (z' 1) ^ i = 1 :=
    ((layerKummerRelProperties_prim (k := k') (L := L') (A := A') hz' 1).pow_eq_one_iff_dvd i).2 hdvd
  rw [hz'i, one_mul]
  have hy'0 : y' ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne_zero] at hy'; exact pow_ne_zero _ hc0 hy'.symm
  set e := y' * c⁻¹ with he
  have he1 : e ^ l = 1 := by rw [he, mul_pow, hy', inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  have hy'e : y' = c * e := by rw [he]; field_simp
  have hag : al g ∈ partnerSubgroup₂ al S := ⟨g, hg, rfl⟩
  have hc1 : al g c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc _ hag
  have he2 : al g e = e := layerKummerRelProperties_fix hz' (al g) e hl he1
  rw [hy'e, map_mul, hc1, he2]

end

end G
end PadicSections

end
