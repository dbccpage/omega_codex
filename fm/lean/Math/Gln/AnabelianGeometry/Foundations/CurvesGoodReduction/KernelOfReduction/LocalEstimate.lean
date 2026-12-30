import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RankOneStatements

namespace PadicSections
namespace V

open B

section Core

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb)

theorem goodReduction_red_mul {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G (G.A.mul_mem _ _ ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_mul]
  rfl

theorem goodReduction_red_add {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a + b) = G.red a + G.red b := by
  rw [Defs_red_mem G (G.A.add_mem _ _ ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_add]
  rfl

theorem goodReduction_red_sub {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a - b) = G.red a - G.red b := by
  rw [Defs_red_mem G (sub_mem ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_sub]
  rfl

theorem goodReduction_red_one : G.red 1 = 1 := by
  rw [Defs_red_mem G G.A.one_mem, ← map_one G.res]
  rfl

theorem red_eq_zero_iff_valuation_lt_one {a : F} (ha : a ∈ G.A) : G.red a = 0 ↔ G.A.valuation a < 1 := by
  rw [Defs_red_mem G ha]
  exact G.res_eq_zero ⟨a, ha⟩

theorem mem_of_valuation_lt_one₂ {a : F} (ha : G.A.valuation a < 1) : a ∈ G.A :=
  (G.A.valuation_le_one_iff a).1 ha.le

theorem mem_of_valuation_le_one₂ {a : F} (ha : G.A.valuation a ≤ 1) : a ∈ G.A :=
  (G.A.valuation_le_one_iff a).1 ha

theorem red_algebraMap_eq_residue (c : E) (hc : c ∈ O) :
    G.red (algebraMap E F c) = algebraMap (IsLocalRing.ResidueField O) Fb
      (IsLocalRing.residue O ⟨c, hc⟩) := by
  rw [Defs_red_mem G ((G.int_iff c).2 hc)]
  exact G.res_const c hc


theorem residue_disc_local_linear_estimate (W' : HPlace (IsLocalRing.ResidueField O) Fb)
    (hNP : ∀ a : F, a ∈ G.A → (∀ V : HPlace E F, G.RedAt V W' → a ∈ V.1) → G.red a ∈ W'.1)
    {c s ρ : E} {gg P Y : F}
    (hc : G.A.valuation (algebraMap E F c) < 1) (hgg : gg ∈ G.A)
    (hP : G.A.valuation P = 1) (hY : Y ∈ G.A)
    (hs : G.A.valuation (algebraMap E F s) < 1) (hρ : G.A.valuation (algebraMap E F ρ) < 1)
    (hest : G.A.valuation (P - (1 - algebraMap E F s * Y)) ≤
      G.A.valuation (algebraMap E F ρ) ^ 2)
    (hreg : ∀ V : HPlace E F, G.RedAt V W' → (1 + algebraMap E F c * gg) * P⁻¹ ∈ V.1) :
    (G.red Y ∉ W'.1 → G.A.valuation (algebraMap E F s) ≤
        max (G.A.valuation (algebraMap E F c)) (G.A.valuation (algebraMap E F ρ) ^ 2)) ∧
    (G.A.valuation (algebraMap E F s) ≤ G.A.valuation (algebraMap E F c) →
      G.A.valuation (algebraMap E F ρ) ^ 2 < G.A.valuation (algebraMap E F c) →
      W'.1.valuation (G.red gg) ≤ max 1 (W'.1.valuation (G.red Y))) := by
  have hgg1 : G.A.valuation gg ≤ 1 := (G.A.valuation_le_one_iff _).2 hgg
  have hY1 : G.A.valuation Y ≤ 1 := (G.A.valuation_le_one_iff _).2 hY
  have hP0 : P ≠ 0 := by intro h; rw [h, map_zero] at hP; exact zero_ne_one hP
  have hPA : P ∈ G.A := mem_of_valuation_le_one₂ G hP.le
  have hPiA : P⁻¹ ∈ G.A := mem_of_valuation_le_one₂ G (by rw [map_inv₀, hP, inv_one])
  have hcg : G.A.valuation (algebraMap E F c * gg) < 1 := by
    rw [map_mul]
    calc G.A.valuation (algebraMap E F c) * G.A.valuation gg ≤
          G.A.valuation (algebraMap E F c) * 1 := mul_le_mul' le_rfl hgg1
      _ < 1 := by rw [mul_one]; exact hc
  have hcgA : algebraMap E F c * gg ∈ G.A := mem_of_valuation_lt_one₂ G hcg
  have hF'A : 1 + algebraMap E F c * gg ∈ G.A := G.A.add_mem _ _ G.A.one_mem hcgA
  have hsY : G.A.valuation (algebraMap E F s * Y) < 1 := by
    rw [map_mul]
    calc G.A.valuation (algebraMap E F s) * G.A.valuation Y ≤
          G.A.valuation (algebraMap E F s) * 1 := mul_le_mul' le_rfl hY1
      _ < 1 := by rw [mul_one]; exact hs
  have hsYA : algebraMap E F s * Y ∈ G.A := mem_of_valuation_lt_one₂ G hsY
  have hρ2 : G.A.valuation (algebraMap E F ρ) ^ 2 < 1 := pow_lt_one₀ zero_le hρ (by norm_num)
  have he0l : G.A.valuation (P - (1 - algebraMap E F s * Y)) < 1 := lt_of_le_of_lt hest hρ2
  have he0A : P - (1 - algebraMap E F s * Y) ∈ G.A := mem_of_valuation_lt_one₂ G he0l
  have hrF' : G.red (1 + algebraMap E F c * gg) = 1 := by
    rw [goodReduction_red_add G G.A.one_mem hcgA, goodReduction_red_one,
      (red_eq_zero_iff_valuation_lt_one G hcgA).2 hcg, add_zero]
  have hPe : P = (1 - algebraMap E F s * Y) + (P - (1 - algebraMap E F s * Y)) := by ring
  have hrP : G.red P = 1 := by
    rw [hPe, goodReduction_red_add G (sub_mem G.A.one_mem hsYA) he0A,
      goodReduction_red_sub G G.A.one_mem hsYA, goodReduction_red_one, (red_eq_zero_iff_valuation_lt_one G hsYA).2 hsY,
      (red_eq_zero_iff_valuation_lt_one G he0A).2 he0l]
    ring
  have hrPi : G.red P⁻¹ = 1 := by
    have h := goodReduction_red_mul G hPA hPiA
    rw [mul_inv_cancel₀ hP0, goodReduction_red_one, hrP, one_mul] at h
    exact h.symm
  set R := (1 + algebraMap E F c * gg) * P⁻¹ with hR
  set e0 := P - (1 - algebraMap E F s * Y) with he0
  have hRA : R ∈ G.A := G.A.mul_mem _ _ hF'A hPiA
  have hR1 : G.A.valuation R ≤ 1 := (G.A.valuation_le_one_iff _).2 hRA
  have hrR : G.red R = 1 := by rw [hR, goodReduction_red_mul G hF'A hPiA, hrF', hrPi, one_mul]
  have hRYA : R * Y ∈ G.A := G.A.mul_mem _ _ hRA hY
  have hRY : G.red (R * Y) = G.red Y := by rw [goodReduction_red_mul G hRA hY, hrR, one_mul]
  have hRe : G.A.valuation (R * e0) ≤ G.A.valuation (algebraMap E F ρ) ^ 2 := by
    rw [map_mul]
    calc G.A.valuation R * G.A.valuation e0 ≤ 1 * G.A.valuation (algebraMap E F ρ) ^ 2 :=
          mul_le_mul' hR1 hest
      _ = _ := one_mul _
  have hRP : R * P = 1 + algebraMap E F c * gg := by
    rw [hR, mul_assoc, inv_mul_cancel₀ hP0, mul_one]
  have key : R - 1 = algebraMap E F c * gg + algebraMap E F s * (R * Y) - R * e0 := by
    rw [he0]; linear_combination hRP
  refine ⟨fun hYW => ?_, fun hsc hcρ => ?_⟩
  · by_contra hlt
    replace hlt := not_le.1 hlt
    have hvs : 0 < G.A.valuation (algebraMap E F s) := lt_of_le_of_lt zero_le hlt
    have hs0 : algebraMap E F s ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvs; exact lt_irrefl _ hvs
    have hqe : (R - 1) / algebraMap E F s =
        R * Y + (algebraMap E F c * gg - R * e0) / algebraMap E F s := by
      rw [key]; field_simp; ring
    have hnum : G.A.valuation (algebraMap E F c * gg - R * e0) < G.A.valuation (algebraMap E F s) := by
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_left _ _) hlt)
        rw [map_mul]
        calc G.A.valuation (algebraMap E F c) * G.A.valuation gg ≤
              G.A.valuation (algebraMap E F c) * 1 := mul_le_mul' le_rfl hgg1
          _ = G.A.valuation (algebraMap E F c) := mul_one _
      · exact lt_of_le_of_lt hRe (lt_of_le_of_lt (le_max_right _ _) hlt)
    have hsm : G.A.valuation ((algebraMap E F c * gg - R * e0) / algebraMap E F s) < 1 := by
      rw [map_div₀]; exact (div_lt_one₀ hvs).2 hnum
    have hsmA := mem_of_valuation_lt_one₂ G hsm
    have hqA : (R - 1) / algebraMap E F s ∈ G.A := by
      rw [hqe]; exact G.A.add_mem _ _ hRYA hsmA
    have hrq : G.red ((R - 1) / algebraMap E F s) = G.red Y := by
      rw [hqe, goodReduction_red_add G hRYA hsmA, (red_eq_zero_iff_valuation_lt_one G hsmA).2 hsm, add_zero, hRY]
    have hqreg : ∀ V : HPlace E F, G.RedAt V W' → (R - 1) / algebraMap E F s ∈ V.1 := by
      intro V hV
      rw [div_eq_mul_inv, ← map_inv₀]
      exact V.1.mul_mem _ _ (sub_mem (hreg V hV) V.1.one_mem) (V.2.1 _)
    exact hYW (hrq ▸ hNP _ hqA hqreg)
  · have hvc : 0 < G.A.valuation (algebraMap E F c) := lt_of_le_of_lt zero_le hcρ
    have hc0 : algebraMap E F c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvc; exact lt_irrefl _ hvc
    have hqe : (R - 1) / algebraMap E F c =
        gg + (algebraMap E F s / algebraMap E F c) * (R * Y) - R * e0 / algebraMap E F c := by
      rw [key]; field_simp
    have hscA : algebraMap E F s / algebraMap E F c ∈ G.A :=
      mem_of_valuation_le_one₂ G (by rw [map_div₀]; exact (div_le_one₀ hvc).2 hsc)
    have hsm : G.A.valuation (R * e0 / algebraMap E F c) < 1 := by
      rw [map_div₀]; exact (div_lt_one₀ hvc).2 (lt_of_le_of_lt hRe hcρ)
    have hsmA := mem_of_valuation_lt_one₂ G hsm
    have hmA : (algebraMap E F s / algebraMap E F c) * (R * Y) ∈ G.A := G.A.mul_mem _ _ hscA hRYA
    have hqA : (R - 1) / algebraMap E F c ∈ G.A := by
      rw [hqe]; exact sub_mem (G.A.add_mem _ _ hgg hmA) hsmA
    have hqreg : ∀ V : HPlace E F, G.RedAt V W' → (R - 1) / algebraMap E F c ∈ V.1 := by
      intro V hV
      rw [div_eq_mul_inv, ← map_inv₀]
      exact V.1.mul_mem _ _ (sub_mem (hreg V hV) V.1.one_mem) (V.2.1 _)
    have hqW := hNP _ hqA hqreg
    have hgg' : gg = (R - 1) / algebraMap E F c -
        (algebraMap E F s / algebraMap E F c) * (R * Y) + R * e0 / algebraMap E F c := by
      rw [hqe]; ring
    have hrg : G.red gg = G.red ((R - 1) / algebraMap E F c) -
        G.red (algebraMap E F s / algebraMap E F c) * G.red Y := by
      rw [hgg', goodReduction_red_add G (sub_mem hqA hmA) hsmA, goodReduction_red_sub G hqA hmA,
        goodReduction_red_mul G hscA hRYA, hRY, (red_eq_zero_iff_valuation_lt_one G hsmA).2 hsm, add_zero]
    have hsc' : s / c ∈ O := (G.int_iff (s / c)).1 (by rw [map_div₀]; exact hscA)
    have hrc : G.red (algebraMap E F s / algebraMap E F c) ∈ W'.1 := by
      rw [← map_div₀, red_algebraMap_eq_residue G _ hsc']
      exact W'.2.1 _
    rw [hrg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le_max ((W'.1.valuation_le_one_iff _).2 hqW) ?_)
    rw [map_mul]
    calc W'.1.valuation (G.red (algebraMap E F s / algebraMap E F c)) * W'.1.valuation (G.red Y) ≤
          1 * W'.1.valuation (G.red Y) :=
          mul_le_mul' ((W'.1.valuation_le_one_iff _).2 hrc) le_rfl
      _ = _ := one_mul _

end Core

end V
end PadicSections
