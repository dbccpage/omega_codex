import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem isKummerCharacter_unique₃ {S : Set (HPlace k L)} (z : ℕ → k) (hz : twRoots k l z) (hl0 : l ≠ 0) (c : ℕ)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (hf : f ≠ 0)
    (hy : ∃ y : twT k L A l S, y ^ (l ^ c) = (f : twT k L A l S))
    (ch ch' : H →* Multiplicative (ZMod (l ^ c))) (h : IsLayerKummerCharacter z c H f ch)
    (h' : IsLayerKummerCharacter z c H f ch') : ch = ch' := by
  obtain ⟨y, hy⟩ := hy
  have hn : NeZero (l ^ c) := ⟨pow_ne_zero _ hl0⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hf
    have : ((f : twT k L A l S)) = 0 := by rw [← hy, zero_pow (pow_ne_zero _ hl0)]
    exact Subtype.ext this
  have hprim : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z c))) (l ^ c) :=
    (hz c).1.map_of_injective ((algebraMap L (twT k L A l S)).comp (algebraMap k L)).injective
  ext g
  have e1 := h g y hy
  have e2 := h' g y hy
  rw [e1] at e2
  have e3 := mul_right_cancel₀ hy0 e2
  have e4 := hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e3
  exact congrArg Multiplicative.ofAdd (ZMod.val_injective _ e4)

end G
end PadicSections

end
