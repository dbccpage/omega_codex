import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace V

open B

section
variable {L FL F : Type} [Field L] [Field FL] [Field F] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F]

theorem TowAbB_deg1 {V : HPlace L FL} (hV : V.deg = 1) {a : FL} (ha : a ∈ V.1) :
    ∃ ℓ : L, V.1.valuation (a - algebraMap L FL ℓ) < 1 := by
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have nz : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h1 : V.1.valuation (1 : FL) < 1 := h
    rw [map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨ℓ, hℓ⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 hV
    (Submodule.Quotient.mk ⟨a, ha⟩)
  refine ⟨ℓ, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hℓ
  have h2 : V.1.valuation (ℓ • (1 : FL) - a) < 1 := hℓ
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact h2

variable (agree : ∀ c : L, algebraMap FL F (algebraMap L FL c) =
    algebraMap (AlgebraicClosure L) F (algebraMap L (AlgebraicClosure L) c))
  {V : HPlace L FL} {W : ValuationSubring F} (hW : W.comap (algebraMap FL F) = V.1)
include agree hW

theorem TowAbB_const (c : AlgebraicClosure L) : algebraMap (AlgebraicClosure L) F c ∈ W := by
  obtain ⟨P, hP, hPc⟩ := (Algebra.IsIntegral.isIntegral (R := L) c)
  let φ : L →+* W := RingHom.codRestrict ((algebraMap FL F).comp (algebraMap L FL)) W
    (fun x => by
      have h := V.2.1 x
      rw [← hW] at h
      exact h)
  have hI : IsIntegral W (algebraMap (AlgebraicClosure L) F c) := by
    refine ⟨P.map φ, hP.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap W F).comp φ =
        (algebraMap (AlgebraicClosure L) F).comp (algebraMap L (AlgebraicClosure L)) :=
      RingHom.ext fun x => agree x
    rw [e, ← Polynomial.hom_eval₂, hPc, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hI
  rw [← hy]
  exact y.2

theorem TowAbB_max {a : FL} (ha : V.1.valuation a < 1) : W.valuation (algebraMap FL F a) < 1 := by
  have haV : a ∈ V.1 := (V.1.valuation_le_one_iff a).1 ha.le
  have haW : algebraMap FL F a ∈ W := by rw [← hW] at haV; exact haV
  refine lt_of_le_of_ne ((W.valuation_le_one_iff _).2 haW) fun h1 => ?_
  have hinv : (algebraMap FL F a)⁻¹ ∈ W :=
    (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
  rw [← map_inv₀] at hinv
  have hinvV : a⁻¹ ∈ V.1 := by rw [← hW]; exact hinv
  have h2 := (V.1.valuation_le_one_iff _).2 hinvV
  rw [map_inv₀] at h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hv0 : V.1.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have h3 := mul_le_of_le_one_right' (a := V.1.valuation a) h2
  rw [mul_inv_cancel₀ hv0] at h3
  exact lt_irrefl _ (h3.trans_lt ha)

theorem TowAbB_res {n : ℕ} (a : Fin n → FL) (e : Fin n → AlgebraicClosure L) (ℓ : Fin n → L)
    (hℓ : ∀ k, V.1.valuation (a k - algebraMap L FL (ℓ k)) < 1) :
    W.valuation (∑ k, algebraMap FL F (a k) * algebraMap (AlgebraicClosure L) F (e k) -
      algebraMap (AlgebraicClosure L) F (∑ k, algebraMap L (AlgebraicClosure L) (ℓ k) * e k)) < 1 := by
  have e1 : ∑ k, algebraMap FL F (a k) * algebraMap (AlgebraicClosure L) F (e k) -
      algebraMap (AlgebraicClosure L) F (∑ k, algebraMap L (AlgebraicClosure L) (ℓ k) * e k) =
      ∑ k, algebraMap FL F (a k - algebraMap L FL (ℓ k)) * algebraMap (AlgebraicClosure L) F (e k) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_sub, agree, sub_mul]
  rw [e1]
  exact Valuation.map_sum_lt _ one_ne_zero fun k _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2
      (TowAbB_const agree hW (e k)))).trans_lt (TowAbB_max agree hW (hℓ k))

theorem TowAbB_mem {n : ℕ} (a : Fin n → FL) (e : Fin n → AlgebraicClosure L)
    (ha : ∀ k, a k ∈ V.1) :
    ∑ k, algebraMap FL F (a k) * algebraMap (AlgebraicClosure L) F (e k) ∈ W := by
  refine W.sum_mem fun k _ => W.mul_mem _ _ ?_ (TowAbB_const agree hW (e k))
  have h := ha k
  rw [← hW] at h
  exact h

theorem TowAbB_key {V' : HPlace L FL} (hV : V'.deg = 1) (hW' : W.comap (algebraMap FL F) = V'.1)
    {n : ℕ} (a : Fin n → FL) (e : Fin n → AlgebraicClosure L) (he : LinearIndependent L e)
    (hz : ∑ k, algebraMap FL F (a k) * algebraMap (AlgebraicClosure L) F (e k) ∈ W) :
    ∀ k, a k ∈ V'.1 := by
  by_contra hne
  push_neg at hne
  obtain ⟨k1, hk1⟩ := hne
  obtain ⟨k0, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => V'.1.valuation (a k)) ⟨k1, Finset.mem_univ _⟩
  have ht1 : 1 < V'.1.valuation (a k0) :=
    lt_of_lt_of_le (not_le.1 fun h => hk1 ((V'.1.valuation_le_one_iff _).1 h))
      (hmax k1 (Finset.mem_univ _))
  have ht0 : a k0 ≠ 0 := by
    intro h
    rw [h, map_zero] at ht1
    exact not_lt.2 zero_le ht1
  have hvt0 : V'.1.valuation (a k0) ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hb : ∀ k, a k * (a k0)⁻¹ ∈ V'.1 := fun k => (V'.1.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]
    calc V'.1.valuation (a k) * (V'.1.valuation (a k0))⁻¹
        ≤ V'.1.valuation (a k0) * (V'.1.valuation (a k0))⁻¹ := by
          gcongr; exact hmax k (Finset.mem_univ _)
      _ = 1 := mul_inv_cancel₀ hvt0)
  choose ℓ hℓ using fun k => TowAbB_deg1 hV (hb k)
  have hℓ0 : ℓ k0 ≠ 0 := by
    intro h0
    have h := hℓ k0
    rw [mul_inv_cancel₀ ht0, h0, map_zero, sub_zero, map_one] at h
    exact lt_irrefl _ h
  have hc0 : ∑ k, algebraMap L (AlgebraicClosure L) (ℓ k) * e k ≠ 0 := by
    intro h0
    have h1 : ∑ k, ℓ k • e k = 0 := by
      rw [← h0]
      simp only [Algebra.smul_def]
    exact hℓ0 (Fintype.linearIndependent_iff.1 he ℓ h1 k0)
  set c := ∑ k, algebraMap L (AlgebraicClosure L) (ℓ k) * e k
  have hcW : W.valuation (algebraMap (AlgebraicClosure L) F c) = 1 := by
    have h1 := TowAbB_const agree hW c
    have h2 := TowAbB_const agree hW c⁻¹
    have hv0 : W.valuation (algebraMap (AlgebraicClosure L) F c) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hc0)
    refine le_antisymm ((W.valuation_le_one_iff _).2 h1) ?_
    have h3 := (W.valuation_le_one_iff _).2 h2
    rw [map_inv₀, map_inv₀] at h3
    by_contra hlt
    push_neg at hlt
    have h4 := mul_le_of_le_one_right' (a := W.valuation (algebraMap (AlgebraicClosure L) F c)) h3
    rw [mul_inv_cancel₀ hv0] at h4
    exact lt_irrefl _ (h4.trans_lt hlt)
  have hres := TowAbB_res agree hW' (fun k => a k * (a k0)⁻¹) e ℓ hℓ
  have hsum : W.valuation (∑ k, algebraMap FL F (a k * (a k0)⁻¹) *
      algebraMap (AlgebraicClosure L) F (e k)) = 1 := by
    have e2 : ∑ k, algebraMap FL F (a k * (a k0)⁻¹) * algebraMap (AlgebraicClosure L) F (e k) =
        algebraMap (AlgebraicClosure L) F c + (∑ k, algebraMap FL F (a k * (a k0)⁻¹) *
          algebraMap (AlgebraicClosure L) F (e k) - algebraMap (AlgebraicClosure L) F c) := by ring
    rw [e2, Valuation.map_add_eq_of_lt_left W.valuation (by rw [hcW]; exact hres), hcW]
  have hsum2 : ∑ k, algebraMap FL F (a k * (a k0)⁻¹) * algebraMap (AlgebraicClosure L) F (e k) =
      (algebraMap FL F (a k0))⁻¹ *
        ∑ k, algebraMap FL F (a k) * algebraMap (AlgebraicClosure L) F (e k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_inv₀]
    ring
  rw [hsum2, map_mul, map_inv₀] at hsum
  have hvT0 : W.valuation (algebraMap FL F (a k0)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht0)
  have heq : W.valuation (∑ k, algebraMap FL F (a k) * algebraMap (AlgebraicClosure L) F (e k)) =
      W.valuation (algebraMap FL F (a k0)) := by
    have h5 := hsum
    rw [inv_mul_eq_one₀ hvT0] at h5
    exact h5.symm
  have hT : algebraMap FL F (a k0) ∈ W :=
    (W.valuation_le_one_iff _).1 (heq ▸ (W.valuation_le_one_iff _).2 hz)
  have htV : a k0 ∈ V'.1 := by rw [← hW']; exact hT
  exact absurd ((V'.1.valuation_le_one_iff _).2 htV) (not_le.2 ht1)

end

end V
end PadicSections

end
