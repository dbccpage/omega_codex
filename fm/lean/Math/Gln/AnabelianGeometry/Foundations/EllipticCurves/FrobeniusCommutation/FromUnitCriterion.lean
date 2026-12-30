import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ChordSlopePower
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem chordUnitPowerTransport_of_unitCriterion (hUn : LeadingCoefficientUnitCriterion) : ChordUnitPowerTransport := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e hSh x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' hO hO' hy0 hy0' hx1 hy1 hx1' hy1' a1 a2 a3 a4
  have hp : l.Prime := Fact.out
  have hl2 : l ≠ 2 := E.ok.1
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by
    have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp, Padic.norm_p] at h2
    rw [h2]; exact P.ul.2.2.1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hlρ
  have hq0 : l ^ (2 * f) ≠ 0 := (pow_pos hp.pos _).ne'
  have hx' : ‖x'‖ ≤ 1 := hSh.2.2.1
  have hy' : ‖y'‖ ≤ 1 := hSh.2.2.2.1
  have hTx := hasPowerCoefficients_self S x' hx' (fun j n => ((hSh.2.2.2.2.2 j).1 n).1)
  have hTy := hasPowerCoefficients_self S y' hy' (fun j n => ((hSh.2.2.2.2.2 j).1 n).2.1)
  have hc1 : ∀ s : ℂ_[l], ‖s‖ ≤ 1 → ‖S.C.c s‖ ≤ 1 := fun s hs => (norm_cover_const_le₂ S.C s).trans hs
  have hsub1 : ∀ u v : S.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u - v‖ ≤ 1 := fun u v hu hv => by
    have := S.C.toCe.um.1
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (by rw [norm_neg]; exact hv))
  have hadd1 : ∀ u v : S.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u + v‖ ≤ 1 := fun u v hu hv => by
    have := S.C.toCe.um.1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  have hmul1 : ∀ u v : S.K, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u * v‖ ≤ 1 := fun u v hu hv =>
    (norm_mul_le _ _).trans (mul_le_one₀ hu (norm_nonneg _) hv)
  have hunit : ∀ z : ℂ_[l], IsAwayFromConstantTerms S x' e z → ∃ v, ‖v‖ ≤ 1 ∧ (x' - S.C.c z) * v = 1 := by
    intro z hz
    refine hUn l r (IntegerSubring₃ k) S.K S.D S.C _ (hsub1 _ _ hx' (hc1 z hz.1)) fun j => ?_
    by_cases hej : e j = 0
    · refine ⟨0, ?_, fun i hi => ?_⟩
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_pos rfl, norm_sub_rev]
        exact hz.2 j hej
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_neg hi.ne, sub_zero]
        exact ((hSh.2.2.2.2.2 j).1 i).2.2.1 (by rw [hej]; simpa using hi)
    · have hpos : 0 < e j := Nat.pos_of_ne_zero hej
      refine ⟨-(2 * e j : ℤ), ?_, fun i hi => ?_⟩
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_neg (by omega), sub_zero]
        exact (hSh.2.2.2.2.2 j).2 hpos
      · rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_neg (by omega), sub_zero]
        exact ((hSh.2.2.2.2.2 j).1 i).2.2.1 hi
  obtain ⟨v, hv, hav⟩ := hunit x₀ hO
  obtain ⟨v', hv', hav'⟩ := hunit x₀' hO'
  have hinv : Ring.inverse (x' - S.C.c x₀) = v := Ring.inverse_unit ⟨_, v, hav, by rw [mul_comm]; exact hav⟩
  have hinv' : Ring.inverse (x' - S.C.c x₀') = v' := Ring.inverse_unit ⟨_, v', hav', by rw [mul_comm]; exact hav'⟩
  have hna := hsub1 _ _ hx' (hc1 x₀ hO.1)
  have hna' := hsub1 _ _ hx' (hc1 x₀' hO'.1)
  have T1 := hasPowerCoefficients_sub S.C (2 * f) hlρ hx' (hc1 x₀ hO.1) hTx (hasPowerCoefficients_const S.C hq0 hρ0 a1)
  have T2 := hasPowerCoefficients_inv S.C (2 * f) hlρ hna hna' hv hv' hav hav' T1
  have T3 := hasPowerCoefficients_add S.C (2 * f) hlρ hy' (hc1 y₀ hy0.le) hTy (hasPowerCoefficients_const S.C hq0 hρ0 a2)
  have hB := padicComplex_norm_add_eq_one_of_near hl2 hy0 hy1
  have hB' := padicComplex_norm_add_eq_one_of_near hl2 hy0' hy1'
  have hα : ‖(x₁ - x₀) / (y₁ + y₀)‖ < 1 := by rw [norm_div, hB, div_one]; exact hx1
  have hα' : ‖(x₁' - x₀') / (y₁' + y₀')‖ < 1 := by rw [norm_div, hB', div_one]; exact hx1'
  have T5 := hasPowerCoefficients_const S.C hq0 hρ0 (norm_chord_slope_sub_pow_le hl2 (2 * f) hlρ hO.1 hy0 hy0' hx1 hy1 hx1' hy1' a1 a2 a3 a4)
  have hny := hadd1 _ _ hy' (hc1 y₀ hy0.le)
  have hny' := hadd1 _ _ hy' (hc1 y₀' hy0'.le)
  have T6 := hasPowerCoefficients_mul S.C (2 * f) hlρ (hc1 _ hα.le) hny (hc1 _ hα'.le) T5 T3
  have T7 := hasPowerCoefficients_mul S.C (2 * f) hlρ (hmul1 _ _ (hc1 _ hα.le) hny) hv (hmul1 _ _ (hc1 _ hα'.le) hny') T6 T2
  have h11 : ‖(1 : S.K)‖ ≤ 1 := S.C.toCe.um.2.2.1
  have hX := hmul1 _ _ (hmul1 _ _ (hc1 _ hα.le) hny) hv
  have T8 := hasPowerCoefficients_sub S.C (2 * f) hlρ h11 hX (hasPowerCoefficients_one S.C hq0 hρ0) T7
  have hXl : ∀ (s : ℂ_[l]) (Y V : S.K), ‖s‖ < 1 → ‖Y‖ ≤ 1 → ‖V‖ ≤ 1 → U1 (1 - S.C.c s * Y * V) := fun s Y V hs hY hV => by
    show ‖1 - S.C.c s * Y * V - 1‖ < 1
    rw [sub_sub_cancel_left, norm_neg]
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans ?_) hs
    calc ‖S.C.c s * Y‖ * ‖V‖ ≤ ‖S.C.c s * Y‖ * 1 := mul_le_mul_of_nonneg_left hV (norm_nonneg _)
      _ ≤ ‖S.C.c s‖ * ‖Y‖ := by rw [mul_one]; exact norm_mul_le _ _
      _ ≤ ‖s‖ * 1 := mul_le_mul (norm_cover_const_le₂ S.C s) hY (norm_nonneg _) (norm_nonneg _)
      _ = ‖s‖ := mul_one _
  unfold ep
  rw [hinv, hinv']
  exact ⟨hXl _ _ _ hα hny hv, hXl _ _ _ hα' hny' hv', T8⟩

end PadicSections.G.LocalCurveModels
