import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCovers

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem isPrimitiveRoot_proLTowerConstant {z : ℕ → k} (hz : isCompatiblePrimitiveRoots l z) (a : ℕ) :
    IsPrimitiveRoot (proLTowerConstant k L A l (z a)) (l ^ a) :=
  (hz a).1.map_of_injective (f := (algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)) (RingHom.injective _)

theorem galois_fixes_prime_pow_rootOfUnity {z : ℕ → k} (hz : isCompatiblePrimitiveRoots l z) (hl : l.Prime) (g : fullTowerGaloisGroup k L A l) (a : ℕ)
    (ζ : maximalProLExtension k L A l) (h : ζ ^ (l ^ a) = 1) : g ζ = ζ := by
  have : NeZero (l ^ a) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_proLTowerConstant (L := L) (A := A) hz a).eq_pow_of_pow_eq_one h
  rw [← hi, map_pow]
  congr 1
  exact g.commutes _

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem towerKummerRelation_one_pow (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (hz : isCompatiblePrimitiveRoots l z) (hz' : isCompatiblePrimitiveRoots l z') (hl : l.Prime) (S : Subgroup (fullTowerGaloisGroup k L A l)) (a : ℕ)
    (c : maximalProLExtension k' L' A' l) (hc : c ∈ fixedLayer (partnerSubgroup₂ al S)) (hc0 : c ≠ 0) :
    TowerKummerRelation al z z' S a 1 (c ^ (l ^ a)) := by
  refine ⟨one_ne_zero, pow_ne_zero _ hc0, ?_⟩
  intro g hg y y' hy hy' i hgi
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy; exact zero_ne_one hy
  have hgy : g y = y := galois_fixes_prime_pow_rootOfUnity hz hl g a y hy
  have hzi : proLTowerConstant k L A l (z a) ^ i = 1 := by
    rw [hgy] at hgi
    have : (proLTowerConstant k L A l (z a) ^ i - 1) * y = 0 := by rw [sub_mul, ← hgi]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hy0
  have hdvd : l ^ a ∣ i := ((isPrimitiveRoot_proLTowerConstant hz a).pow_eq_one_iff_dvd i).1 hzi
  have hz'i : proLTowerConstant k' L' A' l (z' a) ^ i = 1 := ((isPrimitiveRoot_proLTowerConstant hz' a).pow_eq_one_iff_dvd i).2 hdvd
  rw [hz'i, one_mul]
  set e := y' * c⁻¹ with he
  have he1 : e ^ (l ^ a) = 1 := by
    rw [he, mul_pow, hy', inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  have hy'e : y' = c * e := by rw [he]; field_simp
  have hag : al g ∈ partnerSubgroup₂ al S := Subgroup.mem_map_of_mem _ hg
  have hc1 : al g c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc _ hag
  have he2 : al g e = e := galois_fixes_prime_pow_rootOfUnity hz' hl (al g) a e he1
  rw [hy'e, map_mul, hc1, he2]

theorem towerKummerRelation_pow_one (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (hz : isCompatiblePrimitiveRoots l z) (hz' : isCompatiblePrimitiveRoots l z') (hl : l.Prime) (S : Subgroup (fullTowerGaloisGroup k L A l)) (a : ℕ)
    (c : maximalProLExtension k L A l) (hc : c ∈ fixedLayer S) (hc0 : c ≠ 0) :
    TowerKummerRelation al z z' S a (c ^ (l ^ a)) 1 := by
  refine ⟨pow_ne_zero _ hc0, one_ne_zero, ?_⟩
  intro g hg y y' hy hy' i hgi
  have hc1 : g c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc _ hg
  set e := y * c⁻¹ with he
  have he1 : e ^ (l ^ a) = 1 := by
    rw [he, mul_pow, hy, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  have hye : y = c * e := by rw [he]; field_simp
  have he2 : g e = e := galois_fixes_prime_pow_rootOfUnity hz hl g a e he1
  have hgy : g y = y := by rw [hye, map_mul, hc1, he2]
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy
    exact pow_ne_zero _ hc0 hy.symm
  have hzi : proLTowerConstant k L A l (z a) ^ i = 1 := by
    rw [hgy] at hgi
    have : (proLTowerConstant k L A l (z a) ^ i - 1) * y = 0 := by rw [sub_mul, ← hgi]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hy0
  have hdvd : l ^ a ∣ i := ((isPrimitiveRoot_proLTowerConstant hz a).pow_eq_one_iff_dvd i).1 hzi
  have hz'i : proLTowerConstant k' L' A' l (z' a) ^ i = 1 := ((isPrimitiveRoot_proLTowerConstant hz' a).pow_eq_one_iff_dvd i).2 hdvd
  rw [hz'i, one_mul]
  exact galois_fixes_prime_pow_rootOfUnity hz' hl (al g) a y' hy'

theorem towerKummerRelation_inv (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (hz : isCompatiblePrimitiveRoots l z) (hz' : isCompatiblePrimitiveRoots l z') (hl : l.Prime) (S : Subgroup (fullTowerGaloisGroup k L A l)) (a : ℕ)
    (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l) (h : TowerKummerRelation al z z' S a f f') :
    TowerKummerRelation al z z' S a f⁻¹ f'⁻¹ := by
  obtain ⟨h0, h0', hK⟩ := h
  refine ⟨inv_ne_zero h0, inv_ne_zero h0', ?_⟩
  intro g hg y y' hy hy' i hgi
  have hn : 0 < l ^ a := pow_pos hl.pos _
  have hza : proLTowerConstant k L A l (z a) ^ (l ^ a) = 1 := (isPrimitiveRoot_proLTowerConstant hz a).pow_eq_one
  have hza' : proLTowerConstant k' L' A' l (z' a) ^ (l ^ a) = 1 := (isPrimitiveRoot_proLTowerConstant hz' a).pow_eq_one
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hy; exact inv_ne_zero h0 hy.symm
  have hyi : y⁻¹ ^ (l ^ a) = f := by rw [inv_pow, hy, inv_inv]
  have hyi' : y'⁻¹ ^ (l ^ a) = f' := by rw [inv_pow, hy', inv_inv]
  have hsplit : i * (l ^ a - 1) + i = i * l ^ a := by
    have : l ^ a - 1 + 1 = l ^ a := Nat.sub_add_cancel hn
    calc i * (l ^ a - 1) + i = i * (l ^ a - 1 + 1) := by ring
      _ = i * l ^ a := by rw [this]
  have hg1 : g y⁻¹ = proLTowerConstant k L A l (z a) ^ (i * (l ^ a - 1)) * y⁻¹ := by
    rw [map_inv₀, hgi]
    have : proLTowerConstant k L A l (z a) ^ (i * (l ^ a - 1)) * proLTowerConstant k L A l (z a) ^ i = 1 := by
      rw [← pow_add, hsplit, pow_mul', hza, one_pow]
    rw [mul_inv, ← eq_inv_of_mul_eq_one_left this]
  have h2 := hK g hg y⁻¹ y'⁻¹ hyi hyi' _ hg1
  rw [map_inv₀] at h2
  have : proLTowerConstant k' L' A' l (z' a) ^ (i * (l ^ a - 1)) * proLTowerConstant k' L' A' l (z' a) ^ i = 1 := by
    rw [← pow_add, hsplit, pow_mul', hza', one_pow]
  have h3 : (al g) y' = (proLTowerConstant k' L' A' l (z' a) ^ (i * (l ^ a - 1)) * y'⁻¹)⁻¹ := by
    rw [← h2, inv_inv]
  rw [h3, mul_inv, inv_inv, (eq_inv_of_mul_eq_one_right this).symm.trans rfl]

theorem towerKummerRelation_level_one (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (S : Subgroup (fullTowerGaloisGroup k L A l))
    (hd : ∀ a f f', TowerKummerRelation al z z' S (a + 1) f f' → TowerKummerRelation al z z' S a f f') :
    ∀ a, 1 ≤ a → ∀ f f', TowerKummerRelation al z z' S a f f' → TowerKummerRelation al z z' S 1 f f' := by
  intro a ha f f' h
  induction a, ha using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact ih (hd n f f' h)

theorem towerKummerRelation_stabilizer_pow (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (hz : isCompatiblePrimitiveRoots l z) (hz' : isCompatiblePrimitiveRoots l z') (hl : l.Prime)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (b : ℕ) (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l)
    (hR : TowerKummerRelation al z z' H (b + 1) f f') (y : maximalProLExtension k L A l) (y' : maximalProLExtension k' L' A' l)
    (hy : y ^ (l ^ (b + 1)) = f) (hy' : y' ^ (l ^ (b + 1)) = f') :
    TowerKummerRelation al z z' (stabilizerIn₂ H (y ^ (l ^ b))) b (y ^ (l ^ b)) (y' ^ (l ^ b)) := by
  obtain ⟨hf0, hf'0, hK⟩ := hR
  have y0 : y ≠ 0 := by
    rintro rfl
    apply hf0
    rw [← hy, zero_pow (pow_ne_zero _ hl.ne_zero)]
  have y0' : y' ≠ 0 := by
    rintro rfl
    apply hf'0
    rw [← hy', zero_pow (pow_ne_zero _ hl.ne_zero)]
  refine ⟨pow_ne_zero _ y0, pow_ne_zero _ y0', ?_⟩
  intro g hg Y Y' hY hY' i hgi
  have hY1 : Y ^ (l ^ (b + 1)) = f := by
    rw [pow_succ, pow_mul, hY, ← pow_mul, ← pow_succ, hy]
  have hY1' : Y' ^ (l ^ (b + 1)) = f' := by
    rw [pow_succ, pow_mul, hY', ← pow_mul, ← pow_succ, hy']
  have hzb : proLTowerConstant k L A l (z b) = proLTowerConstant k L A l (z (b + 1)) ^ l := by
    rw [← map_pow, ← map_pow, (hz b).2]
  have hzb' : proLTowerConstant k' L' A' l (z' b) = proLTowerConstant k' L' A' l (z' (b + 1)) ^ l := by
    rw [← map_pow, ← map_pow, (hz' b).2]
  rw [hzb, ← pow_mul] at hgi
  rw [hzb', ← pow_mul]
  exact hK g hg.1 Y Y' hY1 hY1' (l * i) hgi

end

end G
end PadicSections

end
