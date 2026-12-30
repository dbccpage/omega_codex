import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.KummerCharacter

noncomputable section

namespace PadicSections
namespace G
namespace LayerKummerTheory

open B FiniteLevelTraceDefs SUnitsModPowers

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem toHom_one {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) {n : ℕ}
    (h : IsOpen ((1 : U →* Multiplicative (ZMod n)).ker : Set U)) : toHom hU 1 h = 0 := by
  apply Subtype.ext; funext u; rfl

theorem toHom_mul {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) {n : ℕ}
    (a b : U →* Multiplicative (ZMod n)) (ha hb hab) :
    toHom hU (a * b) hab = toHom hU a ha + toHom hU b hb := by
  apply Subtype.ext; funext u; rfl

theorem toHom_congr {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) {n : ℕ}
    {a b : U →* Multiplicative (ZMod n)} (e : a = b) (ha hb) : toHom hU a ha = toHom hU b hb := by
  subst e; rfl

def kummerMapOnUnits (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U) :
    UnitsDivisorDivisibleOff Sf (l ^ m) →* Multiplicative (ContinuousHomToZMod U (l ^ m)) where
  toFun f := Multiplicative.ofAdd (toHom hU (chf hK hb hz hU m hSf f) (kummerCharacter_spec hK hb hz hU m hSf f).1)
  map_one' := by
    have h1 : chf hK hb hz hU m hSf 1 = 1 := (kummerCharacter_eq_one_iff hK hb hz hU m hSf 1).2 (Subgroup.one_mem _)
    rw [toHom_congr hU h1 _ (by rw [← h1]; exact (kummerCharacter_spec hK hb hz hU m hSf 1).1), toHom_one]
    rfl
  map_mul' f g := by
    have h := kummerCharacter_mul hK hb hz hU m hSf f g
    rw [toHom_congr hU h _ (by rw [← h]; exact (kummerCharacter_spec hK hb hz hU m hSf (f * g)).1),
      toHom_mul hU _ _ (kummerCharacter_spec hK hb hz hU m hSf f).1 (kummerCharacter_spec hK hb hz hU m hSf g).1]
    rfl

def kap (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U) :
    Xq Sf (l ^ m) →+ ContinuousHomToZMod U (l ^ m) :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift (PowersInDivisibleUnits Sf (l ^ m)) (kummerMapOnUnits hK hb hz hU m hSf) (by
    intro f hf
    have h1 := (kummerCharacter_eq_one_iff hK hb hz hU m hSf f).2 hf
    show Multiplicative.ofAdd (toHom hU _ _) = 1
    rw [toHom_congr hU h1 _ (by rw [← h1]; exact (kummerCharacter_spec hK hb hz hU m hSf f).1), toHom_one]
    rfl))

theorem kap_mk (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (f : UnitsDivisorDivisibleOff Sf (l ^ m)) :
    kap hK hb hz hU m hSf (Additive.ofMul (f : UnitsDivisorDivisibleOff Sf (l ^ m) ⧸ PowersInDivisibleUnits Sf (l ^ m))) =
      toHom hU (chf hK hb hz hU m hSf f) (kummerCharacter_spec hK hb hz hU m hSf f).1 := rfl

theorem kap_bij (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U) :
    Function.Bijective (kap hK hb hz hU m hSf) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    induction y using QuotientGroup.induction_on with
    | H f =>
      have h1 : chf hK hb hz hU m hSf f = 1 := by
        ext u
        have := congrArg (fun φ : ContinuousHomToZMod U (l ^ m) => φ.1 u) hy
        exact Multiplicative.toAdd.injective this
      have h2 := (kummerCharacter_eq_one_iff hK hb hz hU m hSf f).1 h1
      show Additive.ofMul (f : UnitsDivisorDivisibleOff Sf (l ^ m) ⧸ PowersInDivisibleUnits Sf (l ^ m)) = Additive.ofMul 1
      congr 1
      exact (QuotientGroup.eq_one_iff _).2 h2
  · intro φ
    obtain ⟨h1, V, hV, hV0⟩ := φ.2
    let ch : U →* Multiplicative (ZMod (l ^ m)) :=
      { toFun := fun u => Multiplicative.ofAdd (φ.1 u)
        map_one' := by
          have := h1 1 1
          simp only [mul_one] at this
          apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, toAdd_one]
          linear_combination -this
        map_mul' := fun a b => by rw [h1]; rfl }
    have hker : IsOpen (ch.ker : Set U) := by
      apply Subgroup.isOpen_mono (H₁ := V.comap U.subtype)
      · intro u hu
        show Multiplicative.ofAdd (φ.1 u) = 1
        rw [hV0 u hu]; rfl
      · exact continuous_subtype_val.isOpen_preimage _ hV
    obtain ⟨f, hf, hrel⟩ := (hK k L A l S hb z hz U hU m).2.1 ch hker
    have hfU : f ∈ UnitsDivisorDivisibleOff Sf (l ^ m) := by
      show f ∈ twUSet k (towerLayerField U) (Sf : Set (HPlace k (towerLayerField U))) (l ^ m)
      rw [hSf]; exact hf
    refine ⟨Additive.ofMul ((⟨f, hfU⟩ : UnitsDivisorDivisibleOff Sf (l ^ m)) : UnitsDivisorDivisibleOff Sf (l ^ m) ⧸ PowersInDivisibleUnits Sf (l ^ m)), ?_⟩
    rw [kap_mk]
    have e := kummerCharacter_unique₂ hK hb hz hU m hSf ⟨f, hfU⟩ ch hrel
    rw [toHom_congr hU e _ hker]
    apply Subtype.ext; funext u; rfl

end LayerKummerTheory
end G
end PadicSections
