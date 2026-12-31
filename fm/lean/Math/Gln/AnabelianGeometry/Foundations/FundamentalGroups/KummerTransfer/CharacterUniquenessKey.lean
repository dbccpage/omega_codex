import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.KummerCharactersKey
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimitiveRootPowers

noncomputable section

namespace PadicSections
namespace G

open B

namespace KummerCharacterUniqueness

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem prim (hl : 0 < l) {z : ℕ → k} (hz : twRoots k l z) :
    IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z 1))) l := by
  have h := (hz 1).1
  rw [pow_one] at h
  exact (h.map_of_injective (algebraMap k L).injective).map_of_injective
    (algebraMap L (twT k L A l S)).injective

theorem rel_unique [NeZero l] {z : ℕ → k} (hz : twRoots k l z) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (f : towerLayerField H) (ch ch' : H →* Multiplicative (ZMod l)) (h1 : isKummerCharacterOf z H f ch)
    (h2 : isKummerCharacterOf z H f ch') (hy : ∃ y : twT k L A l S, y ^ l = (f : twT k L A l S))
    (hf : (f : twT k L A l S) ≠ 0) : ch = ch' := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  obtain ⟨y, hy⟩ := hy
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow (NeZero.ne l)] at hy; exact hf hy.symm
  ext g
  have e1 := h1 g y hy
  have e2 := h2 g y hy
  rw [e1] at e2
  have e3 := mul_right_cancel₀ hy0 e2
  have e4 := (primitiveRoot_pow_eq_pow_iff_modEq (prim (A := A) (S := S) hl hz) hl).1 e3
  have e5 : (Multiplicative.toAdd (ch g)).val = (Multiplicative.toAdd (ch' g)).val := by
    unfold Nat.ModEq at e4
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at e4
  exact congrArg Multiplicative.ofAdd (ZMod.val_injective l e5)

theorem rel_quot (H : Subgroup (towerGaloisGroup₂ k L A l S)) {z : ℕ → k} (hz : twRoots k l z)
    (n g : towerLayerField H) (ψ : H →* Multiplicative (ZMod l)) (hn : isKummerCharacterOf z H n ψ)
    (hg : isKummerCharacterOf z H g ψ) (hy : ∃ y : twT k L A l S, y ^ l = (g : twT k L A l S))
    (hg0 : (g : twT k L A l S) ≠ 0) (hl : l ≠ 0) : isKummerCharacterOf z H (n / g) 1 := by
  obtain ⟨yg, hyg⟩ := hy
  have hyg0 : yg ≠ 0 := by
    rintro rfl; rw [zero_pow hl] at hyg; exact hg0 hyg.symm
  intro σ y hy
  have hprod : (y * yg) ^ l = (n : twT k L A l S) := by
    rw [mul_pow, hy, hyg, IntermediateField.coe_div, div_mul_cancel₀ _ hg0]
  have a1 := hn σ _ hprod
  have a2 := hg σ _ hyg
  rw [map_mul, a2] at a1
  have a3 : (σ : towerGaloisGroup₂ k L A l S) y * (algebraMap L _ (algebraMap k L (z 1)) ^
      (Multiplicative.toAdd (ψ σ)).val * yg) =
      y * (algebraMap L _ (algebraMap k L (z 1)) ^ (Multiplicative.toAdd (ψ σ)).val * yg) := by
    rw [a1]; ring
  have hne : algebraMap L (twT k L A l S) (algebraMap k L (z 1)) ^
      (Multiplicative.toAdd (ψ σ)).val * yg ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ ((prim (A := A) (S := S) (Nat.pos_of_ne_zero hl) hz).ne_zero hl))
      hyg0
  simpa using mul_right_cancel₀ hne a3

end KummerCharacterUniqueness

end G
end PadicSections

end
