import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Character

noncomputable section

namespace PadicSections
namespace G

open B

def LayerKummerRootsInTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → ∀ c : ℕ,
      letI := layerConstantAlgebra H
      ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∃ y : twT k L A l S,
        y ^ (l ^ c) = ((f : towerLayerField H) : twT k L A l S)

def KummerCharacterSurjective : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → ∀ c : ℕ,
      letI := layerConstantAlgebra H
      ∀ ch : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set H) →
        ∃ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), IsLayerKummerCharacter z c H f ch

def KummerCharacterAtPlaceEqOrder : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → ∀ c : ℕ,
      letI := layerConstantAlgebra H
      ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∀ ch, IsLayerKummerCharacter z c H f ch →
        ∀ (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S), twCan z W si →
        ∀ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
          sdEval H ch (placeElement₂ H si 1) = ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt ((f : towerLayerField H)) V : ℤ) : ZMod (l ^ c))

def KummerRamificationIndex : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      ∀ (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S), twCan z W si →
      ∀ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
      ∃ b : ℕ, sInf {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} = l ^ b ∧
        ∀ tV : towerLayerField H, IsUnif V tV → ∀ x : HPlace k L,
          W.1.comap (algebraMap L (twT k L A l S)) = x.1 → ∀ t : L, IsUnif x t →
          W.1.valuation (((tV : towerLayerField H) : twT k L A l S) ^ (l ^ b)) =
            W.1.valuation (algebraMap L (twT k L A l S) t)

theorem towerKummer_of_roots_surjective_order (hR : LayerKummerRootsInTower) (hS : KummerCharacterSurjective) (hO : KummerCharacterAtPlaceEqOrder) :
    TowerKummerTheory := by
  intro k L A _ _ _ _ _ l S hB z hz H hH c
  letI := layerConstantAlgebra H
  have hl : l.Prime := hB.2.2.2.2.1
  have hA : Algebra.IsAlgebraic L A := hB.2.2.2.1
  have hroot := hR k L A l S hB H hH c
  have hne : ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∀ y : twT k L A l S,
      y ^ (l ^ c) = ((f : towerLayerField H) : twT k L A l S) → y ≠ 0 := by
    intro f _ y hy h0
    rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hy
    exact f.ne_zero (Subtype.ext hy.symm)
  refine ⟨hroot, hS k L A l S hB z hz H hH c, ?_, ?_, ?_, hO k L A l S hB z hz H hH c⟩
  · intro f hf
    obtain ⟨y, hy⟩ := hroot f hf
    exact kummerRelation_one_iff_mem_pow hl hz c H f y hy
  · intro f hf
    obtain ⟨y, hy⟩ := hroot f hf
    exact ⟨layerKummerCharacter hl hz c H f y hy (hne f hf y hy),
      isOpen_ker_kummerCharacter hA hl hz c H f y hy (hne f hf y hy),
      kummerRelation_kummerCharacter hl hz c H f y hy (hne f hf y hy)⟩
  · intro f hf g hg ch ch' h1 h2
    obtain ⟨y, hy⟩ := hroot f hf
    obtain ⟨y', hy'⟩ := hroot g hg
    have hf0 : ((f : towerLayerField H) : twT k L A l S) ≠ 0 := fun h0 => f.ne_zero (Subtype.ext h0)
    have hg0 : ((g : towerLayerField H) : twT k L A l S) ≠ 0 := fun h0 => g.ne_zero (Subtype.ext h0)
    exact kummerRelation_mul hl hz c H f g y y' hy hy' hf0 hg0 ch ch' h1 h2

end G
end PadicSections

end
