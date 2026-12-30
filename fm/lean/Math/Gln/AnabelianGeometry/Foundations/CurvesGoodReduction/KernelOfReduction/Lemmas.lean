import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RegularReduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.ValuationEstimates

namespace PadicSections
namespace V

open B

theorem place_valuation_algebraMap_eq_one₂₅ {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) {c : K}
    (hc : c ≠ 0) : V.1.valuation (algebraMap K L c) = 1 := by
  have h1 : V.1.valuation (algebraMap K L c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap K L c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  by_contra hne
  have hlt : V.1.valuation (algebraMap K L c) < 1 := lt_of_le_of_ne h1 hne
  have e : algebraMap K L c * algebraMap K L c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have h3 : V.1.valuation (algebraMap K L c * algebraMap K L c⁻¹) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl h2) (by rw [mul_one]; exact hlt)
  rw [e, map_one] at h3
  exact lt_irrefl _ h3

section L1

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb)

theorem valuation_algebraMap_le_iff₃ (a b : E) (hb : b ≠ 0) :
    G.A.valuation (algebraMap E F a) ≤ G.A.valuation (algebraMap E F b) ↔
      O.valuation a ≤ O.valuation b := by
  have hb' : algebraMap E F b ≠ 0 := (map_ne_zero _).2 hb
  have hvb : 0 < G.A.valuation (algebraMap E F b) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hb')
  have hvb' : 0 < O.valuation b := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hb)
  rw [← div_le_one₀ hvb, ← map_div₀, ← map_div₀ (algebraMap E F), G.A.valuation_le_one_iff,
    G.int_iff, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb']

theorem valuation_algebraMap_lt_one_iff₅ (a : E) :
    G.A.valuation (algebraMap E F a) < 1 ↔ O.valuation a < 1 := by
  have h := valuation_algebraMap_le_iff₃ G 1 a
  by_cases ha : a = 0
  · subst ha; simp
  rw [map_one, map_one, map_one] at h
  rw [lt_iff_not_ge, lt_iff_not_ge, h ha]

theorem valuation_eq_one_of_red_ne_zero₃ {a : F} (ha : a ∈ G.A) (hr : G.red a ≠ 0) : G.A.valuation a = 1 :=
  le_antisymm ((G.A.valuation_le_one_iff _).2 ha)
    (not_lt.1 fun hlt => hr ((red_eq_zero_iff_valuation_lt_one G ha).2 hlt))

theorem inv_mem_and_red_inv₃ {a : F} (ha1 : G.A.valuation a = 1) :
    a⁻¹ ∈ G.A ∧ G.red a⁻¹ = (G.red a)⁻¹ := by
  have ha : a ∈ G.A := mem_of_valuation_le_one₂ G ha1.le
  have ha0 : a ≠ 0 := by intro h; rw [h, map_zero] at ha1; exact zero_ne_one ha1
  have hi : a⁻¹ ∈ G.A := mem_of_valuation_le_one₂ G (by rw [map_inv₀, ha1, inv_one])
  refine ⟨hi, ?_⟩
  have h := goodReduction_red_mul G ha hi
  rw [mul_inv_cancel₀ ha0, goodReduction_red_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem red_sub_ne (W : HPlace (IsLocalRing.ResidueField O) Fb) {u : F} (hu : u ∈ G.A)
    (hU : IsUnif W (G.red u)) {β : E} (hβ : β ∈ O) :
    G.red (u - algebraMap E F β) ≠ 0 := by
  rw [goodReduction_red_sub G hu ((G.int_iff β).2 hβ), red_algebraMap_eq_residue G β hβ, sub_ne_zero]
  intro he
  have hv := hU.1
  rw [he] at hv
  by_cases h0 : IsLocalRing.residue O ⟨β, hβ⟩ = 0
  · have h1 := Voc_unif_ne_zero W hU
    rw [he, h0, map_zero, map_zero] at h1
    exact h1 rfl
  · rw [place_valuation_algebraMap_eq_one₂₅ W h0] at hv
    exact lt_irrefl _ hv

end L1

end V
end PadicSections
