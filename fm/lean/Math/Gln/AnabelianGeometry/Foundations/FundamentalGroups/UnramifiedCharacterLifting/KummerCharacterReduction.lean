import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement

noncomputable section

namespace PadicSections
namespace G

open B

theorem twRoots_succ_pow_eq {k : Type} [Field k] {l : ℕ} {z : ℕ → k} (hz : twRoots k l z) (c : ℕ) :
    z (c + 1) ^ (l ^ c) = z 1 := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ', pow_mul, (hz (c + 1)).2, ih]

theorem kummerCharacter_val_modEq {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} {z : ℕ → k} (hz : twRoots k l z) (hl : l.Prime)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (c : ℕ) (f u : (towerLayerField H)ˣ)
    (ch1 : H →* Multiplicative (ZMod (l ^ 1))) (ch' : H →* Multiplicative (ZMod (l ^ (c + 1))))
    (hrel : IsLayerKummerCharacter z 1 H (f : towerLayerField H) ch1)
    (hrel' : IsLayerKummerCharacter z (c + 1) H ((f * u ^ l : (towerLayerField H)ˣ) : towerLayerField H) ch')
    (y' : twT k L A l S) (hy' : y' ^ (l ^ (c + 1)) = (((f * u ^ l : (towerLayerField H)ˣ) : towerLayerField H) :
      twT k L A l S)) (g : H) :
    (Multiplicative.toAdd (ch1 g)).val ≡ (Multiplicative.toAdd (ch' g)).val [MOD l] := by
  have hu0 : ((u : towerLayerField H) : twT k L A l S) ≠ 0 := fun h => u.ne_zero (by exact_mod_cast h)
  have hfix : ∀ a : towerLayerField H, (g : towerGaloisGroup₂ k L A l S) (a : twT k L A l S) = a :=
    fun a => (IntermediateField.mem_fixedField_iff H _).1 a.2 _ g.2
  have hxl : (y' ^ (l ^ c) * ((u : towerLayerField H) : twT k L A l S)⁻¹) ^ (l ^ 1) =
      ((f : towerLayerField H) : twT k L A l S) := by
    rw [pow_one, mul_pow, ← pow_mul, ← pow_succ, hy']
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IntermediateField.coe_mul,
      IntermediateField.coe_pow]
    rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hu0)]
  have hx0 : y' ^ (l ^ c) * ((u : towerLayerField H) : twT k L A l S)⁻¹ ≠ 0 := fun h0 => by
    rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hxl
    exact f.ne_zero (by exact_mod_cast hxl.symm)
  have e1 := hrel g _ hxl
  have hZ : (algebraMap L (twT k L A l S) (algebraMap k L (z (c + 1)))) ^ (l ^ c) =
      algebraMap L (twT k L A l S) (algebraMap k L (z 1)) := by
    rw [← map_pow, ← map_pow, twRoots_succ_pow_eq hz c]
  have e2 : (g : towerGaloisGroup₂ k L A l S) (y' ^ (l ^ c) * ((u : towerLayerField H) : twT k L A l S)⁻¹) =
      algebraMap L _ (algebraMap k L (z 1)) ^ (Multiplicative.toAdd (ch' g)).val *
        (y' ^ (l ^ c) * ((u : towerLayerField H) : twT k L A l S)⁻¹) := by
    rw [map_mul, map_pow, map_inv₀, hfix, hrel' g y' hy', mul_pow, ← pow_mul,
      mul_comm _ (l ^ c), pow_mul, hZ, mul_assoc]
  rw [e1] at e2
  have e3 := mul_right_cancel₀ hx0 e2
  rw [← map_pow, ← map_pow, ← map_pow, ← map_pow] at e3
  have e4 := (algebraMap k L).injective ((algebraMap L (twT k L A l S)).injective e3)
  have hp := (hz 1).1
  generalize (Multiplicative.toAdd (ch1 g)).val = a at e4 ⊢
  generalize (Multiplicative.toAdd (ch' g)).val = b at e4 ⊢
  have hn : 0 < l ^ 1 := pow_pos hl.pos 1
  have h5 : z 1 ^ (a % (l ^ 1)) = z 1 ^ (b % (l ^ 1)) := by
    rw [hp.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf]; exact e4
  have h6 := hp.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h5
  rw [pow_one] at h6
  exact h6

end G
end PadicSections

end
