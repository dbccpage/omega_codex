import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.UnitsModPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.KummerCharacterCount
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LayerKummerTheory

open B FiniteLevelTraceDefs SUnitsModPowers

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def toHom {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) {n : ℕ}
    (ch : U →* Multiplicative (ZMod n)) (hch : IsOpen (ch.ker : Set U)) : ContinuousHomToZMod U n :=
  ⟨fun u => Multiplicative.toAdd (ch u), fun a b => by simp [map_mul],
    (ch.ker).map U.subtype, by
      have : (((ch.ker).map U.subtype : Subgroup (towerGaloisGroup₂ k L A l S)) : Set (towerGaloisGroup₂ k L A l S)) =
          Subtype.val '' (ch.ker : Set U) := by ext; simp
      rw [this]; exact hU.isOpenMap_subtype_val _ hch,
    fun u hu => by
      obtain ⟨u', hu', e⟩ := hu
      have : u' = u := Subtype.ext e
      subst this
      have h1 : ch u' = 1 := hu'
      show Multiplicative.toAdd (ch u') = 0
      rw [h1]; rfl⟩

theorem toHom_apply {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) {n : ℕ}
    (ch : U →* Multiplicative (ZMod n)) (hch : IsOpen (ch.ker : Set U)) (u : U) :
    (toHom hU ch hch).1 u = Multiplicative.toAdd (ch u) := rfl

theorem memU {U : Subgroup (towerGaloisGroup₂ k L A l S)} {Sf : Finset (HPlace k (towerLayerField U))}
    (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U) {n : ℕ} (f : UnitsDivisorDivisibleOff Sf n) :
    (f : (towerLayerField U)ˣ) ∈ twUSet k (towerLayerField U) (layerPlaces₂ U) n := by
  rw [← hSf]; exact f.2

def chf (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (f : UnitsDivisorDivisibleOff Sf (l ^ m)) : U →* Multiplicative (ZMod (l ^ m)) :=
  Classical.choose ((hK k L A l S hb z hz U hU m).2.2.2.1 _ (memU hSf f))

theorem kummerCharacter_spec (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (f : UnitsDivisorDivisibleOff Sf (l ^ m)) :
    IsOpen ((chf hK hb hz hU m hSf f).ker : Set U) ∧
      IsLayerKummerCharacter z m U (((f : (towerLayerField U)ˣ)) : towerLayerField U) (chf hK hb hz hU m hSf f) :=
  Classical.choose_spec ((hK k L A l S hb z hz U hU m).2.2.2.1 _ (memU hSf f))

theorem kummerCharacter_unique₂ (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (f : UnitsDivisorDivisibleOff Sf (l ^ m)) (ch : U →* Multiplicative (ZMod (l ^ m)))
    (h : IsLayerKummerCharacter z m U (((f : (towerLayerField U)ˣ)) : towerLayerField U) ch) : chf hK hb hz hU m hSf f = ch := by
  have hl0 : l ≠ 0 := hb.2.2.2.2.1.ne_zero
  refine isKummerCharacter_unique₃ z hz hl0 m U _ (f : (towerLayerField U)ˣ).ne_zero ?_ _ _
    (kummerCharacter_spec hK hb hz hU m hSf f).2 h
  exact (hK k L A l S hb z hz U hU m).1 _ (memU hSf f)

theorem kummerCharacter_mul (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (f g : UnitsDivisorDivisibleOff Sf (l ^ m)) :
    chf hK hb hz hU m hSf (f * g) = chf hK hb hz hU m hSf f * chf hK hb hz hU m hSf g := by
  apply kummerCharacter_unique₂
  have := (hK k L A l S hb z hz U hU m).2.2.2.2.1 _ (memU hSf f) _ (memU hSf g) _ _
    (kummerCharacter_spec hK hb hz hU m hSf f).2 (kummerCharacter_spec hK hb hz hU m hSf g).2
  simpa using this

theorem kummerCharacter_eq_one_iff (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (f : UnitsDivisorDivisibleOff Sf (l ^ m)) : chf hK hb hz hU m hSf f = 1 ↔ f ∈ PowersInDivisibleUnits Sf (l ^ m) := by
  rw [Subgroup.mem_subgroupOf, ← (hK k L A l S hb z hz U hU m).2.2.1 _ (memU hSf f)]
  constructor
  · intro h
    have := (kummerCharacter_spec hK hb hz hU m hSf f).2
    rwa [h] at this
  · intro h
    exact kummerCharacter_unique₂ hK hb hz hU m hSf f 1 h

end LayerKummerTheory
end G
end PadicSections
