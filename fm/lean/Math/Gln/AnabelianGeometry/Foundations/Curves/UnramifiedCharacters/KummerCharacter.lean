import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterVanishing

open B

def cst {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (E : IntermediateField L (twT k L A l S)) : Subfield E :=
  ((algebraMap L E).comp (algebraMap k L)).fieldRange

theorem zmod_zero {k : Type} [Field k] {l : ℕ} (hl : l.Prime) {z : k}
    (hz : IsPrimitiveRoot z (l ^ 1)) (j : ZMod (l ^ 1)) (h : z ^ j.val = 1) : j = 0 := by
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hd := (hz.pow_eq_one_iff_dvd _).1 h
  have h0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt j)
  exact (ZMod.val_eq_zero j).1 h0

theorem val_const {M : Type} [Field M] (W : ValuationSubring M) {c : M} (hc : c ≠ 0)
    (h1 : c ∈ W) (h2 : c⁻¹ ∈ W) : W.valuation c = 1 := by
  have a1 := (W.valuation_le_one_iff c).2 h1
  have a2 := (W.valuation_le_one_iff c⁻¹).2 h2
  have a3 : W.valuation c * W.valuation c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  refine le_antisymm a1 ?_
  calc (1 : _) = W.valuation c * W.valuation c⁻¹ := a3.symm
    _ ≤ W.valuation c * 1 := by gcongr
    _ = W.valuation c := mul_one _

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} {S : Set (HPlace k L)}

theorem zero_of (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} (ch : H →* Multiplicative (ZMod (l ^ 1))) (g : H)
    (h : z 1 ^ (Multiplicative.toAdd (ch g)).val = 1) : ch g = 1 :=
  toAdd_eq_zero.1 (zmod_zero hl (hz 1).1 _ h)

theorem fix (hl : l.Prime) {z : ℕ → k} (hz : twRoots k l z)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} {f : IntermediateField.fixedField H}
    {ch : H →* Multiplicative (ZMod (l ^ 1))} (hch : IsLayerKummerCharacter z 1 H f ch)
    {y : twT k L A l S} (hy : y ^ (l ^ 1) = ((f : IntermediateField.fixedField H) : twT k L A l S))
    (hy0 : y ≠ 0) (g : H) : ch g = 1 ↔ (g : towerGaloisGroup₂ k L A l S) y = y := by
  have hg := hch g y hy
  constructor
  · intro h1; rw [hg, h1]; simp
  · intro h1
    rw [hg] at h1
    have h2 : (algebraMap L (twT k L A l S) (algebraMap k L (z 1))) ^
        (Multiplicative.toAdd (ch g)).val = 1 :=
      mul_right_cancel₀ hy0 (h1.trans (one_mul y).symm)
    apply zero_of hl hz
    apply ((algebraMap L (twT k L A l S)).comp (algebraMap k L)).injective
    simp only [RingHom.comp_apply, map_pow, map_one]
    exact h2

end KummerCharacterVanishing
end G
end PadicSections

end
