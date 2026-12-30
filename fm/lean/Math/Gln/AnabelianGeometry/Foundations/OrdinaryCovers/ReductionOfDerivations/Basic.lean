import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace Z

open B V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem RFwdBase_red_add (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a + b) = G.red a + G.red b := by
  rw [Defs_red_mem G ha, Defs_red_mem G hb, Defs_red_mem G (G.A.add_mem _ _ ha hb), ← map_add]
  rfl

theorem RFwdBase_red_mul (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G ha, Defs_red_mem G hb, Defs_red_mem G (G.A.mul_mem _ _ ha hb), ← map_mul]
  rfl

theorem RFwdBase_red_one (G : GoodRed E O F Fb) : G.red 1 = 1 := by
  rw [Defs_red_mem G G.A.one_mem]
  exact map_one G.res

theorem RFwdBase_red_eq_zero (G : GoodRed E O F Fb) {a : F} (ha : a ∈ G.A) :
    G.red a = 0 ↔ G.A.valuation a < 1 := by
  rw [Defs_red_mem G ha]
  exact G.res_eq_zero ⟨a, ha⟩

theorem RFwdBase_mem_iff (G : GoodRed E O F Fb) (a : F) : a ∈ G.A ↔ G.A.valuation a ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff G.A a).symm

theorem RFwdBase_val_one (G : GoodRed E O F Fb) {a : F} (ha : a ∈ G.A) (h0 : G.red a ≠ 0) :
    G.A.valuation a = 1 := by
  have h1 : G.A.valuation a ≤ 1 := (RFwdBase_mem_iff G a).1 ha
  have h2 : ¬ G.A.valuation a < 1 := fun h => h0 ((RFwdBase_red_eq_zero G ha).2 h)
  exact le_antisymm h1 (not_lt.1 h2)

theorem RFwdBase_inv (G : GoodRed E O F Fb) {a : F} (ha : a ∈ G.A) (h1 : G.A.valuation a = 1) :
    a⁻¹ ∈ G.A ∧ G.red a⁻¹ * G.red a = 1 := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  have hi : a⁻¹ ∈ G.A := by
    rw [RFwdBase_mem_iff, map_inv₀, h1, inv_one]
  refine ⟨hi, ?_⟩
  rw [← RFwdBase_red_mul G hi ha, inv_mul_cancel₀ ha0, RFwdBase_red_one]

theorem RFwdBase_der_max (G : GoodRed E O F Fb) (de : Derivation E F F)
    (hde : ∀ a ∈ G.A, de a ∈ G.A) {a : F} (ha : a ∈ G.A) (hlt : G.A.valuation a < 1) :
    G.A.valuation (de a) < 1 := by
  by_cases ha0 : a = 0
  · rw [ha0, map_zero, map_zero]; exact zero_lt_one
  obtain ⟨c, hc⟩ := G.val_surj a
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero, map_zero, Valuation.zero_iff] at hc; exact ha0 hc
  have hcF0 : algebraMap E F c ≠ 0 := (map_ne_zero _).2 hc0
  set b := a / algebraMap E F c with hbdef
  have hb : b ∈ G.A := by
    rw [RFwdBase_mem_iff, hbdef, map_div₀, ← hc, div_self]
    rw [Ne, Valuation.zero_iff]; exact ha0
  have hab : a = c • b := by
    rw [Algebra.smul_def, hbdef, mul_div_cancel₀ _ hcF0]
  rw [hab, de.map_smul, Algebra.smul_def, map_mul, ← hc]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((RFwdBase_mem_iff G _).1 (hde b hb))) hlt

end Z
end PadicSections
