import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterUniqueness₂

open B

def placeEquiv₂ {k F : Type} [Field k] [Field F] [Algebra k F] (K0 : Subfield F)
    (hK : ∀ x, x ∈ K0 ↔ ∃ c : k, algebraMap k F c = x) : HPlace K0 F ≃ HPlace k F where
  toFun V := ⟨V.1, fun c => V.2.1 ⟨_, (hK _).2 ⟨c, rfl⟩⟩, V.2.2⟩
  invFun V := ⟨V.1, fun c => by
    obtain ⟨c', hc'⟩ := (hK c).1 c.2
    have := V.2.1 c'
    rw [hc'] at this
    exact this, V.2.2⟩
  left_inv V := rfl
  right_inv V := rfl

theorem mem_kummerUnitSet_of_dvd_divisor {k F : Type} [Field k] [Field F] [Algebra k F] (K0 : Subfield F)
    (hK : ∀ x, x ∈ K0 ↔ ∃ c : k, algebraMap k F c = x) (S : Set (HPlace k F)) (n : ℕ)
    (f : Fˣ) (D : HDiv K0 F) (hD : IsDivOf K0 F (f : F) D) (hn : ∀ V, (n : ℤ) ∣ D V) :
    f ∈ twUSet k F S n := by
  refine ⟨Finsupp.equivMapDomain (placeEquiv₂ K0 hK) D, fun V t ht => ?_, fun V _ => ?_⟩
  · rw [Finsupp.equivMapDomain_apply]
    exact hD ((placeEquiv₂ K0 hK).symm V) t ht
  · rw [Finsupp.equivMapDomain_apply]
    exact hn _

theorem rel_uniq {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (z : ℕ → k) (hz : twRoots k l z) (hl : l.Prime)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (hf : f ≠ 0) (y : twT k L A l S)
    (hy : y ^ (l ^ 1) = (f : twT k L A l S)) (ch ch' : H →* Multiplicative (ZMod (l ^ 1)))
    (h1 : IsLayerKummerCharacter z 1 H f ch) (h2 : IsLayerKummerCharacter z 1 H f ch') : ch = ch' := by
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy
    exact hf (Subtype.ext hy.symm)
  have hinj : Function.Injective ((algebraMap L (twT k L A l S)).comp (algebraMap k L)) :=
    RingHom.injective _
  have hpr : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z 1))) (l ^ 1) :=
    (hz 1).1.map_of_injective hinj
  ext x
  have e1 := h1 x y hy
  have e2 := h2 x y hy
  have e := mul_right_cancel₀ hy0 (e1.symm.trans e2)
  have hv := hpr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e
  exact congrArg Multiplicative.ofAdd (ZMod.val_injective _ hv)

end KummerCharacterUniqueness₂
end G
end PadicSections

end
