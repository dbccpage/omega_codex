import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.InverseSeriesCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section N
variable {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

theorem coverRing_ext_coeff {x y : K} (h : ∀ j i, C.co x j i = C.co y j i) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (C.nr _ 0 le_rfl).2 fun j i => by rw [map_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem exists_coeff_eq_of_bounded (f : LaurentCoefficientFamily r ℂ_[l]) (hb : ∀ j i, ‖f j i‖ ≤ 1) (hz : ∀ j, ∀ᶠ i in atBot, f j i = 0) : ∃ x, C.co x = f :=
  (C.rg f).2 ⟨⟨1, hb⟩, fun j => tendsto_const_nhds.congr' ((hz j).mono fun _ hi => hi.symm)⟩

theorem exists_inv_one_add_of_positive_part (pp : K) (hp0 : ∀ j n, n ≤ 0 → C.co pp j n = 0) (hpn : ‖pp‖ ≤ 1) : ∃ G : K, ‖G‖ ≤ 1 ∧ (1 + pp) * G = 1 := by
  have hpb : ∀ j (k : ℕ), ‖C.co pp j k‖ ≤ 1 := fun j k => norm_coeff_le_one_of_norm_le_one C hpn j k
  have hgb : ∀ j (i : ℤ), ‖(if 0 ≤ i then InverseSeriesCoeff (fun k : ℕ => C.co pp j k) i.toNat else 0)‖ ≤ 1 := fun j i => by
    split_ifs
    · exact norm_inverseSeriesCoeff_le_one _ (hpb j) _
    · simp
  obtain ⟨G, hG⟩ := exists_coeff_eq_of_bounded C (fun j i => if 0 ≤ i then InverseSeriesCoeff (fun k : ℕ => C.co pp j k) i.toNat else 0) hgb
    (fun j => Filter.eventually_atBot.2 ⟨-1, fun i hi => by rw [if_neg (by omega)]⟩)
  refine ⟨G, (C.nr G 1 zero_le_one).2 fun j i => by rw [hG]; exact hgb j i, ?_⟩
  apply coverRing_ext_coeff C
  intro j n
  have hm := C.mu (1 + pp) G j n
  have hq : ∀ i, C.co (1 + pp) j i = (if i = 0 then 1 else 0) + C.co pp j i := fun i => by
    rw [map_add, Pi.add_apply, Pi.add_apply, laurent_coeff_one₃]
  rw [laurent_coeff_one₃]
  by_cases hn : n < 0
  · have hz : (fun i => C.co (1 + pp) j i * C.co G j (n - i)) = fun _ => 0 := by
      funext i
      rw [hq, hG]
      by_cases hi : i < 0
      · rw [if_neg (by omega), hp0 j i hi.le, add_zero, zero_mul]
      · dsimp only
        rw [if_neg (show ¬ (0 ≤ n - i) by omega), mul_zero]
    rw [hz] at hm
    rw [if_neg (by omega)]
    exact hm.unique hasSum_zero
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
    have hsupp : ∀ i ∉ (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)),
        C.co (1 + pp) j i * C.co G j (N - i) = 0 := by
      intro i hi
      rw [hq, hG]
      by_cases hi0 : i < 0
      · rw [if_neg (by omega), hp0 j i hi0.le, add_zero, zero_mul]
      · have hNi : (N : ℤ) < i := by
          by_contra hc
          apply hi
          rw [Finset.mem_image]
          exact ⟨i.toNat, Finset.mem_range.2 (by omega), by omega⟩
        dsimp only
        rw [if_neg (show ¬ (0 ≤ (N : ℤ) - i) by omega), mul_zero]
    have h2 := hm.unique (hasSum_sum_of_ne_finset_zero hsupp)
    rw [h2, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    have h3 : ∀ k ∈ Finset.range (N + 1), C.co (1 + pp) j (k : ℤ) * C.co G j ((N : ℤ) - k) =
        (if k = 0 then 1 else C.co pp j k) * InverseSeriesCoeff (fun k : ℕ => C.co pp j k) (N - k) := by
      intro k hk
      have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [hq, hG]
      dsimp only
      rw [if_pos (show (0 : ℤ) ≤ (N : ℤ) - k by omega), show ((N : ℤ) - k).toNat = N - k by omega]
      by_cases hk0 : k = 0
      · subst hk0; simp [hp0 j 0 le_rfl]
      · rw [if_neg (show ¬ ((k : ℤ) = 0) by exact_mod_cast hk0), if_neg hk0, zero_add]
    rw [Finset.sum_congr rfl h3, sum_mul_inverseSeriesCoeff]
    simp
end N

end PadicSections.G.LocalCurveModels
