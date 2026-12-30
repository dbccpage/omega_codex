import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.LayerLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.ProcyclicCharacter

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem divisibleDivisorUnits_mem_layer_unitSet {H : Subgroup (towerGaloisGroup₂ k L A l S)} (f : divisibleDivisorUnits k (towerLayerField H) (l ^ 1)) :
    (f : (towerLayerField H)ˣ) ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := by
  obtain ⟨E, hE⟩ := f.2
  exact ⟨(l ^ 1) • E, hE, fun V _ => by
    rw [Finsupp.smul_apply, nsmul_eq_mul]; exact_mod_cast dvd_mul_right _ _⟩

variable (hK : TowerKummerTheory) (hb : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z)
  (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))

include hK hb hz hH in
theorem isKummerCharacter_unique (f : (towerLayerField H)ˣ) (hf : f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1))
    (ch ch' : H →* Multiplicative (ZMod (l ^ 1))) (h : IsLayerKummerCharacter z 1 H (f : towerLayerField H) ch)
    (h' : IsLayerKummerCharacter z 1 H (f : towerLayerField H) ch') : ch = ch' := by
  obtain ⟨y, hy⟩ := (hK k L A l S hb z hz H hH 1).1 f hf
  exact isKummerCharacter_unique₂ z hz hb.2.2.2.2.1.pos H (f : towerLayerField H) f.ne_zero y hy ch ch' h h'

def layerKummerCharacter₂ (f : divisibleDivisorUnits k (towerLayerField H) (l ^ 1)) : H →* Multiplicative (ZMod (l ^ 1)) :=
  Classical.choose ((hK k L A l S hb z hz H hH 1).2.2.2.1 (f : (towerLayerField H)ˣ) (divisibleDivisorUnits_mem_layer_unitSet f))

theorem layerKummerCharacter₂_spec (f : divisibleDivisorUnits k (towerLayerField H) (l ^ 1)) :
    IsOpen ((layerKummerCharacter₂ hK hb z hz H hH f).ker : Set H) ∧
      IsLayerKummerCharacter z 1 H ((f : (towerLayerField H)ˣ) : towerLayerField H) (layerKummerCharacter₂ hK hb z hz H hH f) :=
  Classical.choose_spec
    ((hK k L A l S hb z hz H hH 1).2.2.2.1 (f : (towerLayerField H)ˣ) (divisibleDivisorUnits_mem_layer_unitSet f))

theorem layerKummerCharacter₂_eq (f : divisibleDivisorUnits k (towerLayerField H) (l ^ 1)) (ch : H →* Multiplicative (ZMod (l ^ 1)))
    (h : IsLayerKummerCharacter z 1 H ((f : (towerLayerField H)ˣ) : towerLayerField H) ch) : layerKummerCharacter₂ hK hb z hz H hH f = ch :=
  isKummerCharacter_unique hK hb z hz H hH _ (divisibleDivisorUnits_mem_layer_unitSet f) _ _ (layerKummerCharacter₂_spec hK hb z hz H hH f).2 h

include hK hb hz hH in
theorem isKummerCharacter_one_iff_mem_pow (f : divisibleDivisorUnits k (towerLayerField H) (l ^ 1)) :
    IsLayerKummerCharacter z 1 H ((f : (towerLayerField H)ˣ) : towerLayerField H) 1 ↔ (f : (towerLayerField H)ˣ) ∈ twPow (towerLayerField H) (l ^ 1) :=
  (hK k L A l S hb z hz H hH 1).2.2.1 _ (divisibleDivisorUnits_mem_layer_unitSet f)

def layerKummerMap : divisibleDivisorUnits k (towerLayerField H) (l ^ 1) →* (H →* Multiplicative (ZMod (l ^ 1))) where
  toFun f := layerKummerCharacter₂ hK hb z hz H hH f
  map_one' := by
    apply layerKummerCharacter₂_eq
    exact (isKummerCharacter_one_iff_mem_pow hK hb z hz H hH 1).2 (Subgroup.one_mem _)
  map_mul' f g := by
    apply layerKummerCharacter₂_eq
    exact (hK k L A l S hb z hz H hH 1).2.2.2.2.1 _ (divisibleDivisorUnits_mem_layer_unitSet f) _ (divisibleDivisorUnits_mem_layer_unitSet g) _ _
      (layerKummerCharacter₂_spec hK hb z hz H hH f).2 (layerKummerCharacter₂_spec hK hb z hz H hH g).2

theorem layerKummerMap_ker :
    (layerKummerMap hK hb z hz H hH).ker = (twPow (towerLayerField H) (l ^ 1)).subgroupOf (divisibleDivisorUnits k (towerLayerField H) (l ^ 1)) := by
  ext f
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← isKummerCharacter_one_iff_mem_pow hK hb z hz H hH f]
  constructor
  · intro h
    have := (layerKummerCharacter₂_spec hK hb z hz H hH f).2
    change layerKummerCharacter₂ hK hb z hz H hH f = 1 at h
    rwa [h] at this
  · intro h
    exact layerKummerCharacter₂_eq hK hb z hz H hH f 1 h

end G
end PadicSections

end
