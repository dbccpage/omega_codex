import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.UniformizerPowers

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem maximalIdeal_eq_span_uniformizer₂ {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) :
    IsLocalRing.maximalIdeal v.1 = Ideal.span {uniformizerInValuationRing ht} := by
  ext a
  rw [mem_maximalIdeal_iff_valuation_le_uniformizer ht, ← pow_one (uniformizerInValuationRing ht), mem_span_uniformizer_pow_iff ht 1, pow_one]

theorem maxpow_eq {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) :
    (IsLocalRing.maximalIdeal v.1) ^ n = Ideal.span {uniformizerInValuationRing ht ^ n} := by
  rw [maximalIdeal_eq_span_uniformizer₂ ht, Ideal.span_singleton_pow]

theorem mem_maxpow {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) (a : v.1) :
    a ∈ (IsLocalRing.maximalIdeal v.1) ^ n ↔ v.1.valuation (a : K) ≤ v.1.valuation t ^ n := by
  rw [maxpow_eq ht, mem_span_uniformizer_pow_iff]

theorem card_quotient_maximalIdeal_pow {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) :
    Nat.card (v.1 ⧸ (IsLocalRing.maximalIdeal v.1) ^ n) = Nat.card (PlaceResidueField ka K v) ^ n := by
  rw [maxpow_eq ht]
  exact index_span_uniformizer_pow ht n

theorem mk_eq_mk_maximalIdeal_pow_iff {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) (a b : v.1) :
    Ideal.Quotient.mk ((IsLocalRing.maximalIdeal v.1) ^ n) a = Ideal.Quotient.mk _ b ↔
      v.1.valuation ((a : K) - b) ≤ v.1.valuation t ^ n := by
  rw [Ideal.Quotient.eq, mem_maxpow ht]
  rfl

theorem isUnit_of_isUnit_mk_maximalIdeal_pow {v : B.HPlace ka K} {n : ℕ} (hn : 1 ≤ n) (a : v.1)
    (h : IsUnit (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal v.1) ^ n) a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hb
  have hm : a * b' - 1 ∈ IsLocalRing.maximalIdeal v.1 := Ideal.pow_le_self (by omega) hb
  by_contra hu
  have ha : a ∈ IsLocalRing.maximalIdeal v.1 := (IsLocalRing.mem_maximalIdeal a).2 (mem_nonunits_iff.2 hu)
  have h1 : (1 : v.1) ∈ IsLocalRing.maximalIdeal v.1 := by
    have := Ideal.sub_mem _ (Ideal.mul_mem_right b' _ ha) hm
    simpa using this
  exact (IsLocalRing.maximalIdeal.isMaximal v.1).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem valuation_eq_one_of_isUnit_place {v : B.HPlace ka K} (a : v.1) (h : IsUnit a) : v.1.valuation (a : K) = 1 :=
  (ValuationSubring.valuation_eq_one_iff v.1 a).1 h

theorem finite_quotient_maximalIdeal_pow₃ {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) (hk : Finite (PlaceResidueField ka K v)) :
    Finite (v.1 ⧸ (IsLocalRing.maximalIdeal v.1) ^ n) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quotient_maximalIdeal_pow ht]
  exact pow_ne_zero _ Nat.card_pos.ne'

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
