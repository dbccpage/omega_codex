import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.KummerPrimeLevelKey

noncomputable section

namespace PadicSections
namespace G

open B

namespace KummerCharacterModPrime

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem up_eq_one (x : Multiplicative (ZMod l)) : up l x = 1 ↔ x = 1 := by
  constructor
  · intro h; rw [← down_up l x, h, map_one]
  · rintro rfl; exact map_one _

theorem ker_up {H : Subgroup (towerGaloisGroup₂ k L A l S)} (ch : H →* Multiplicative (ZMod l)) :
    ((up l).comp ch).ker = ch.ker := by
  ext g; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, up_eq_one]

theorem rel_iff (z : ℕ → k) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H)
    (ch : H →* Multiplicative (ZMod l)) :
    isKummerCharacterOf z H f ch ↔ IsLayerKummerCharacter z 1 H f ((up l).comp ch) := by
  constructor
  · intro h g y hy
    rw [MonoidHom.comp_apply, up_val]
    exact h g y (by rwa [pow_one] at hy)
  · intro h g y hy
    have := h g y (by rwa [pow_one])
    rwa [MonoidHom.comp_apply, up_val] at this

theorem uset_eq (F : Type) [Field F] [Algebra k F] (T : Set (HPlace k F)) :
    twUSet k F T (l ^ 1) = twUSet k F T l := by rw [pow_one]

theorem root_of_unity_mem_constants (hK : TowerKummerTheory) (hB : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l, ∃ y : twT k L A l S,
      y ^ l = ((f : towerLayerField H) : twT k L A l S) := by
  letI := layerConstantAlgebra H
  intro f hf
  obtain ⟨h1, -⟩ := hK k L A l S hB z hz H hH 1
  obtain ⟨y, hy⟩ := h1 f (by rwa [uset_eq])
  exact ⟨y, by rwa [pow_one] at hy⟩

theorem kex (hK : TowerKummerTheory) (hB : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ ch : H →* Multiplicative (ZMod l), IsOpen (ch.ker : Set H) →
      ∃ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l, isKummerCharacterOf z H (f : towerLayerField H) ch := by
  letI := layerConstantAlgebra H
  intro ch hch
  obtain ⟨-, h2, -⟩ := hK k L A l S hB z hz H hH 1
  obtain ⟨f, hf, hr⟩ := h2 ((up l).comp ch) (by rw [ker_up]; exact hch)
  exact ⟨f, by rwa [uset_eq] at hf, (rel_iff z H _ ch).2 hr⟩

theorem ktriv (hK : TowerKummerTheory) (hB : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l,
      (isKummerCharacterOf z H (f : towerLayerField H) 1 ↔ f ∈ twPow (towerLayerField H) l) := by
  letI := layerConstantAlgebra H
  intro f hf
  obtain ⟨-, -, h3, -⟩ := hK k L A l S hB z hz H hH 1
  have := h3 f (by rwa [uset_eq])
  rw [rel_iff, MonoidHom.comp_one, this, pow_one]

theorem kummer_characters_open_subgroup (hK : TowerKummerTheory) (hB : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l, ∃ ch : H →* Multiplicative (ZMod l),
      IsOpen (ch.ker : Set H) ∧ isKummerCharacterOf z H (f : towerLayerField H) ch := by
  letI := layerConstantAlgebra H
  intro f hf
  obtain ⟨-, -, -, h4, -⟩ := hK k L A l S hB z hz H hH 1
  obtain ⟨ch', ho, hr⟩ := h4 f (by rwa [uset_eq])
  have he : (up l).comp ((down l).comp ch') = ch' := by
    ext g; exact congrArg Multiplicative.toAdd (up_down l (ch' g))
  refine ⟨(down l).comp ch', ?_, (rel_iff z H _ _).2 (by rw [he]; exact hr)⟩
  rw [← ker_up, he]; exact ho

end KummerCharacterModPrime

end G
end PadicSections

end
