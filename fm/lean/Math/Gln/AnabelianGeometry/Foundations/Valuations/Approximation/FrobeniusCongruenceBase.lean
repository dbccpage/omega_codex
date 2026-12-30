import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.ValuationSubrings
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G

theorem pow_prime_pow_mul_eq_self₅ {R : Type} [Monoid R] (p : ℕ) {y : R} {a : ℕ} (h : y ^ (p ^ a) = y) (t : ℕ) :
    y ^ (p ^ (a * t)) = y := by
  induction t with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]

theorem valuation_sub_lt_one_iff_residue_eq {F : Type} [Field F] (W : ValuationSubring F) {y z : F} (hy : y ∈ W)
    (hz : z ∈ W) :
    W.valuation (y - z) < 1 ↔ IsLocalRing.residue W ⟨y, hy⟩ = IsLocalRing.residue W ⟨z, hz⟩ := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem charP_residueField_valuationSubring₃ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.RatFuncZModClosure p)) :
    CharP (IsLocalRing.ResidueField W) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  have h0 : ((p : ℕ) : HE.RatFuncZModClosure p) = 0 := by
    have := map_natCast ((algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))) p
    rw [ZMod.natCast_self, map_zero] at this
    exact this.symm
  have h1 : ((p : ℕ) : W) = 0 := Subtype.ext (by simpa using h0)
  rw [← map_natCast (IsLocalRing.residue W), h1, map_zero]

theorem exists_uniform_frobenius_congr_ratFunc (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.RatFuncZModClosure p)) (hW : W ≠ ⊤) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ b : RatFunc (ZMod p), algebraMap _ (HE.RatFuncZModClosure p) b ∈ W →
      W.valuation (algebraMap _ (HE.RatFuncZModClosure p) b ^ (p ^ D) - algebraMap _ (HE.RatFuncZModClosure p) b) < 1 := by
  let V : B.HPlace (ZMod p) (RatFunc (ZMod p)) :=
    ⟨W.comap (algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)), fun c => by
      rw [ValuationSubring.mem_comap, ← ZMod.natCast_zmod_val c, map_natCast, map_natCast]
      exact natCast_mem W _, comap_algebraMap_ne_top₂ hW⟩
  obtain ⟨D, hD1, hD⟩ := exists_valuation_frobenius_sub_lt_one₂ (ZMod p) (RatFunc (ZMod p)) (ratFunc_isFunField (ZMod p)) V
  refine ⟨D, hD1, fun b hb => ?_⟩
  have := hD b (ValuationSubring.mem_comap.2 hb)
  rw [Nat.card_zmod] at this
  have h2 := (comap_valuation_lt_one_iff₁₅ W (algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)) _).1 this
  simpa [map_sub, map_pow] using h2

end G
end PadicSections
