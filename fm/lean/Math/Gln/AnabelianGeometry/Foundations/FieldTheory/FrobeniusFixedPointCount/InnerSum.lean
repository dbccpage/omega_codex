import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.Characters
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.FiniteSubfield
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.TraceNorm
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.Telescoping

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticFixedInnerSum

variable {p : ℕ} [NeZero p] {F : Type} [Field F] [Fintype F] [CharP F p]

open Classical in
lemma inner (hp : p.Prime) (hp2 : p ≠ 2) (hq : Fintype.card F = p ^ 2)
    {ψ χ : F → AlgebraicClosure ℚ} (hψ : IsTraceAddChar p ψ) (hχ : IsFaithfulMulChar χ) (t₀ : F) (m : ℕ)
    (hm : 1 ≤ m) (x : AlgebraicClosure F) (hx : x ^ (Fintype.card F ^ m) = x) :
    ∑ h : ShiftScaleGroup p F,
      (if x ≠ 0 ∧ FrobeniusOrbitNorm F m x = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ∧
          FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) +
              FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) ^ p =
            -(((Multiplicative.toAdd h.1).val : ℕ) : AlgebraicClosure F)
        then QuadraticFamilyWeight p ψ χ h else 0) =
      ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x))) *
        χ (PreimageInBaseField (FrobeniusOrbitNorm F m x)) := by
  have : Fact p.Prime := ⟨hp⟩
  have := FrobeniusTraceNormPow.charP_algebraicClosure_finiteField (F := F) (p := p)
  set w : (AlgebraicClosure F) := x ^ 2 + algebraMap F (AlgebraicClosure F) t₀ * x with hw
  by_cases hx0 : x = 0
  · have hN : FrobeniusOrbitNorm F m x = 0 := by
      unfold FrobeniusOrbitNorm
      exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp [hx0])
    have hD : PreimageInBaseField (0 : (AlgebraicClosure F)) = 0 := by
      rw [← map_zero (algebraMap F (AlgebraicClosure F)), BaseFieldPreimage.down_map]
    simp only [hx0, ne_eq, not_true_eq_false, false_and, if_false, Finset.sum_const_zero]
    rw [← hx0, hN, hD, hχ.1, mul_zero]
  · set n := FrobeniusOrbitNorm F m x with harderNarasimhan_def
    have hn : n ^ Fintype.card F = n := FrobeniusTraceNormPow.frobeniusOrbitNorm_pow_card_eq_self m x hx
    have hn0 : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hx0)
    set ν := PreimageInBaseField n with hν_def
    have hν : algebraMap F (AlgebraicClosure F) ν = n := BaseFieldPreimage.map_down n hn
    have hν0 : ν ≠ 0 := by
      intro h; apply hn0; rw [← hν, h, map_zero]
    have e : Fintype.card F ^ m = p ^ (2 * m) := by rw [hq, pow_mul]
    have key : ∀ u : (AlgebraicClosure F), u ^ (Fintype.card F ^ m) = iterateFrobenius (AlgebraicClosure F) p (2 * m) u := by
      intro u; rw [iterateFrobenius_def, e]
    have hwQ : w ^ (Fintype.card F ^ m) = w := by
      rw [hw, key, map_add, map_mul, map_pow, ← key, ← key, hx, ← map_pow,
        FiniteField.pow_card_pow]
    set T := FrobeniusOrbitTrace F m w with hT_def
    have hT : T ^ Fintype.card F = T := FrobeniusTraceNormPow.tr_pow hq m w hwQ
    set u := PreimageInBaseField T with hu_def
    have hu : algebraMap F (AlgebraicClosure F) u = T := BaseFieldPreimage.map_down T hT
    have hv : (T + T ^ p) ^ p = T + T ^ p := by
      rw [add_pow_char, ← pow_mul, ← sq, ← hq, hT, add_comm]
    obtain ⟨b, hb⟩ := ArtinSchreierTelescoping.exists_zmod (T + T ^ p) hv
    have hcast : ∀ c : ZMod p, ((c.val : ℕ) : (AlgebraicClosure F)) = ZMod.cast c := fun c => ZMod.natCast_val c
    have hnb : ((((-b : ZMod p)).val : ℕ) : (AlgebraicClosure F)) = -(T + T ^ p) := by
      rw [hcast, ZMod.cast_neg (dvd_refl p), ← hcast, hb]
    let h₀ : ShiftScaleGroup p F := (Multiplicative.ofAdd (-b), (Units.mk0 ν hν0)⁻¹)
    have hiff : ∀ h : ShiftScaleGroup p F, (x ≠ 0 ∧ n = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ∧
        T + T ^ p = -(((Multiplicative.toAdd h.1).val : ℕ) : (AlgebraicClosure F))) ↔ h = h₀ := by
      rintro ⟨a, ζ⟩
      constructor
      · rintro ⟨-, h1, h2⟩
        have ha : Multiplicative.toAdd a = -b := by
          apply ZMod.castHom_injective (AlgebraicClosure F)
          simp only [ZMod.castHom_apply]
          rw [← hcast, ← hcast, hnb, h2, neg_neg]
        have hz : ζ⁻¹ = Units.mk0 ν hν0 := by
          apply Units.ext
          apply (algebraMap F (AlgebraicClosure F)).injective
          rw [Units.val_mk0, hν, h1]
        refine Prod.ext ?_ ?_
        · exact ha
        · simp only [h₀]; rw [← hz, inv_inv]
      · intro h
        simp only [h₀, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hx0, ?_, ?_⟩
        · rw [inv_inv, Units.val_mk0, hν]
        · rw [toAdd_ofAdd, hnb, neg_neg]
    rw [Fintype.sum_congr _ (fun h => if h = h₀ then QuadraticFamilyWeight p ψ χ h else 0)
      (fun h => if_congr (hiff h) rfl rfl)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hbF : ((((-b : ZMod p)).val : ℕ) : F) = -(u + u ^ p) := by
      apply (algebraMap F (AlgebraicClosure F)).injective
      rw [map_natCast, hnb, map_neg, map_add, map_pow, hu]
    simp only [QuadraticFamilyWeight, h₀, toAdd_ofAdd, inv_inv, Units.val_mk0, hbF, neg_neg]
    rw [QuadraticWeightCharSum.psi_half hp hp2 hψ u]

end QuadraticFixedInnerSum
end G
end PadicSections
