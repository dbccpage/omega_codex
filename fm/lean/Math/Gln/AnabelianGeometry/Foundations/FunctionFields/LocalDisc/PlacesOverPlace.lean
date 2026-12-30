import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace H

open PadicSections.B

theorem LPtOntoA_lt_one_iff {K : Type} [Field K] (V : ValuationSubring K) {a : K} (ha : a ≠ 0) :
    V.valuation a < 1 ↔ a⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, not_le, V.valuation.one_lt_val_iff (inv_ne_zero ha), inv_inv]

theorem LPtOntoA_const {K F : Type} [Field K] [Field F] [Algebra K F] (Q : HPlace K F) {c : K}
    (hc : c ≠ 0) : Q.1.valuation (algebraMap K F c) = 1 := by
  have h1 : Q.1.valuation (algebraMap K F c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)
  refine le_antisymm h1 ?_
  by_contra h
  rw [not_le] at h
  have h2 : Q.1.valuation (algebraMap K F c)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (Q.1.valuation_le_one_iff _).2 (Q.2.1 c⁻¹)
  have h3 := (LPtOntoA_lt_one_iff Q.1 ((map_ne_zero _).2 hc)).1 h
  exact h3 ((Q.1.valuation_le_one_iff _).1 (by rw [map_inv₀] at h2 ⊢; exact h2))

section

variable {E FZ FY : Type} [Field E] [Field FZ] [Field FY] [Algebra E FZ] [Algebra E FY]
  [Algebra FZ FY] [IsScalarTower E FZ FY]

omit [IsScalarTower E FZ FY] in
theorem LPtOntoA_lt_iff {Vz : HPlace E FZ} {Q : HPlace E FY}
    (hQ : ∀ a : FZ, a ∈ Vz.1 ↔ algebraMap FZ FY a ∈ Q.1) (a : FZ) :
    Q.1.valuation (algebraMap FZ FY a) < 1 ↔ Vz.1.valuation a < 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [LPtOntoA_lt_one_iff _ ha, LPtOntoA_lt_one_iff _ ((map_ne_zero _).2 ha), ← map_inv₀, hQ]

theorem LPtOntoA_exists_over (Vz : HPlace E FZ) :
    ∃ Q : HPlace E FY, ∀ a : FZ, a ∈ Vz.1 ↔ algebraMap FZ FY a ∈ Q.1 := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap FZ FY).comp Vz.1.subtype)
  have key : ∀ a : FZ, algebraMap FZ FY a ∈ A → a ∈ Vz.1 := by
    intro a ha
    by_contra hn
    have hinv : a⁻¹ ∈ Vz.1 := (Vz.1.mem_or_inv_mem a).resolve_left hn
    have ha0 : a ≠ 0 := by rintro rfl; exact hn Vz.1.zero_mem
    have hu : IsUnit (((algebraMap FZ FY).comp Vz.1.subtype).codRestrict A.toSubring hA
        ⟨a⁻¹, hinv⟩) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap FZ FY a, ha⟩, ?_⟩
      apply Subtype.ext
      simp [ha0]
    obtain ⟨⟨b, hb⟩, hb'⟩ := isUnit_iff_exists_inv.1 (IsUnit.of_map _ _ hu)
    have hb2 : a⁻¹ * b = 1 := congrArg Subtype.val hb'
    rw [inv_mul_eq_one₀ ha0] at hb2
    exact hn (hb2 ▸ hb)
  refine ⟨⟨A, fun c => ?_, fun htop => Vz.2.2 ?_⟩, fun a => ⟨fun h => hA ⟨a, h⟩, key a⟩⟩
  · rw [IsScalarTower.algebraMap_apply E FZ FY]
    exact hA ⟨_, Vz.2.1 c⟩
  · exact eq_top_iff.2 fun x _ => key x (htop ▸ ValuationSubring.mem_top _)

theorem LPtOntoA_root (Q : HPlace E FY) {n : ℕ} (hn : 0 < n) {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (y : FY) (F y1 : E) (hy1 : y1 ^ n = F)
    (hF : Q.1.valuation (y ^ n - algebraMap E FY F) < 1) :
    ∃ i : ℕ, Q.1.valuation (y - algebraMap E FY (ζ ^ i * y1)) < 1 := by
  have h := congrArg (Polynomial.aeval y) (X_pow_sub_C_eq_prod hζ hn hy1)
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_prod] at h
  rw [h, map_prod] at hF
  by_contra hc
  simp only [not_exists, not_lt] at hc
  exact absurd hF (not_lt.2 (Finset.one_le_prod' fun i _ => hc i))

theorem LPtOntoA_push {Vz : HPlace E FZ} {Q : HPlace E FY}
    (hQ : ∀ a : FZ, a ∈ Vz.1 ↔ algebraMap FZ FY a ∈ Q.1) (δ : ConstantPreservingAut₃ E FY)
    (hδ : ∀ c : FZ, δ.σ (algebraMap FZ FY c) = algebraMap FZ FY c) {ζ : E} (hζ : ζ ≠ 0) {y : FY}
    (hy : δ.σ y = algebraMap E FY ζ * y) {c : E}
    (hc : Q.1.valuation (y - algebraMap E FY c) < 1) :
    (∀ a : FZ, a ∈ Vz.1 ↔ algebraMap FZ FY a ∈ (HPlace.push δ.inv Q).1) ∧
      (HPlace.push δ.inv Q).1.valuation (y - algebraMap E FY (ζ * c)) < 1 := by
  have hmem : ∀ x : FY, x ∈ (HPlace.push δ.inv Q).1 ↔ δ.σ x ∈ Q.1 := fun x => by
    simp [HPlace.push, ConstantPreservingAut₃.inv, ValuationSubring.mem_comap]
  have hlt : ∀ x : FY, (HPlace.push δ.inv Q).1.valuation x < 1 ↔ Q.1.valuation (δ.σ x) < 1 :=
    fun x => by
      have := HPlace.push_le_iff δ.inv Q 1 x
      have e : ∀ z, δ.inv.σ.symm z = δ.σ z := fun z => rfl
      simp only [e, map_one] at this
      rw [← not_le, this, not_le]
  have hE : ∀ e : E, δ.σ (algebraMap E FY e) = algebraMap E FY e := fun e => by
    rw [IsScalarTower.algebraMap_apply E FZ FY, hδ]
  refine ⟨fun a => by rw [hQ, hmem, hδ], ?_⟩
  rw [hlt, map_sub, hy, hE, map_mul, ← mul_sub, map_mul, LPtOntoA_const Q hζ, one_mul]
  exact hc

theorem LPtOntoA_iter {Vz : HPlace E FZ} {Q : HPlace E FY}
    (hQ : ∀ a : FZ, a ∈ Vz.1 ↔ algebraMap FZ FY a ∈ Q.1) (δ : ConstantPreservingAut₃ E FY)
    (hδ : ∀ c : FZ, δ.σ (algebraMap FZ FY c) = algebraMap FZ FY c) {ζ : E} (hζ : ζ ≠ 0) {y : FY}
    (hy : δ.σ y = algebraMap E FY ζ * y) {c : E}
    (hc : Q.1.valuation (y - algebraMap E FY c) < 1) (K : ℕ) :
    ∃ Q' : HPlace E FY, (∀ a : FZ, a ∈ Vz.1 ↔ algebraMap FZ FY a ∈ Q'.1) ∧
      Q'.1.valuation (y - algebraMap E FY (ζ ^ K * c)) < 1 := by
  induction K with
  | zero => exact ⟨Q, hQ, by simpa using hc⟩
  | succ K ih =>
    obtain ⟨Q', h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := LPtOntoA_push h1 δ hδ hζ hy h2
    exact ⟨_, h3, by rw [pow_succ', mul_assoc]; exact h4⟩

end

end H
end PadicSections
