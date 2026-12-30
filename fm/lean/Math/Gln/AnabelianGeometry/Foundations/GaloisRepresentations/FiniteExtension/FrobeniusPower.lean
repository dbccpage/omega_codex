import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPowerCharpolyReduction

open Polynomial Matrix CharpolyOfMatrixPower RootsOfUnityModPrimePower HR

variable (PP : ValuationSubring Qb) (p c : ℕ)

theorem reductionModPow_pow {b : Qb} (hb : b ∈ PP) (k : ℕ) : reduceModPrimePow₃ PP p c (b ^ k) = (reduceModPrimePow₃ PP p c b) ^ k := by
  unfold reduceModPrimePow₃
  rw [dif_pos (pow_mem hb k), dif_pos hb, ← map_pow]
  rfl

theorem val_pow_eq_one {b : Qb} {k : ℕ} (hk : 1 ≤ k) :
    PP.valuation (b ^ k) = 1 ↔ PP.valuation b = 1 := by
  rw [map_pow]
  have hk0 : k ≠ 0 := by omega
  constructor
  · intro h
    apply le_antisymm
    · exact (pow_le_one_iff_of_nonneg zero_le hk0).1 h.le
    · exact (one_le_pow_iff_of_nonneg zero_le hk0).1 h.ge
  · intro h; rw [h, one_pow]

theorem bound_pow {b : Qb} {Ne dH k : ℕ}
    (h : PP.valuation (b ^ Ne) ≤ PP.valuation ((p : Qb) ^ dH) ∨
      PP.valuation ((b ^ Ne)⁻¹) ≤ PP.valuation ((p : Qb) ^ dH)) :
    PP.valuation ((b ^ k) ^ Ne) ≤ PP.valuation ((p : Qb) ^ (dH * k)) ∨
      PP.valuation (((b ^ k) ^ Ne)⁻¹) ≤ PP.valuation ((p : Qb) ^ (dH * k)) := by
  rw [← pow_mul, mul_comm k Ne, pow_mul, pow_mul]
  rcases h with h | h
  · left
    have := pow_le_pow_left₀ zero_le h k
    rwa [← map_pow, ← map_pow] at this
  · right
    rw [← inv_pow]
    have := pow_le_pow_left₀ zero_le h k
    rwa [← map_pow, ← map_pow] at this

theorem charpoly_clause (hp : PP.valuation (p : Qb) < 1) (hc : 1 ≤ c) {m : ℕ}
    (V : Matrix (Fin m) (Fin m) (PP ⧸ Ideal.span {((p : PP) ^ c)})) (B : Multiset Qb)
    (hV : V.charpoly = ((B.filter fun b => PP.valuation b = 1).map
      fun b => X - C (reduceModPrimePow₃ PP p c b)).prod) {k : ℕ} (hk : 1 ≤ k) :
    (V ^ k).charpoly = (((B.map (· ^ k)).filter fun a => PP.valuation a = 1).map
      fun a => X - C (reduceModPrimePow₃ PP p c a)).prod := by
  have := nontriv PP p c hp hc
  obtain ⟨ζ, hζ⟩ := roots_quot PP p c k (by omega)
  have hV' : V.charpoly = (((B.filter fun b => PP.valuation b = 1).map (reduceModPrimePow₃ PP p c)).map
      fun b => X - C b).prod := by rw [hV, Multiset.map_map]; rfl
  rw [charpoly_pow V _ hV' k (by omega) ζ hζ, Multiset.map_map, Multiset.filter_map,
    Multiset.map_map]
  have hf : (B.filter ((fun a => PP.valuation a = 1) ∘ fun b => b ^ k)) =
      B.filter fun b => PP.valuation b = 1 :=
    Multiset.filter_congr fun b _ => val_pow_eq_one PP (k := k) hk
  rw [hf]
  congr 1
  apply Multiset.map_congr rfl
  intro b hb
  have hb1 := (Multiset.mem_filter.1 hb).2
  have hbP : b ∈ PP := by rw [← PP.valuation_le_one_iff, hb1]
  simp only [Function.comp_apply]
  rw [reductionModPow_pow PP p c hbP]

end FrobeniusPowerCharpolyReduction
end G
end PadicSections
