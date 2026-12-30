import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.SimpleExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.UnramifiedValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.OrderOfPower

namespace PadicSections
namespace G
open B

theorem zpow_injective_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h0 : x ≠ 0)
    (h1 : x < 1) {a b : ℤ} (h : x ^ a = x ^ b) : a = b := by
  have hp : 0 < x := zero_lt_iff.2 h0
  rcases lt_trichotomy a b with hab | hab | hab
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hp h1).2 hab
    rw [h] at this; exact absurd this (lt_irrefl _)
  · exact hab
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hp h1).2 hab
    rw [h] at this; exact absurd this (lt_irrefl _)

theorem mem_support_divisorReductionMod_iff {k F : Type} [Field k] [Field F] [Algebra k F] {l : ℕ} [NeZero l]
    (D : HDiv k F) (V : HPlace k F) : V ∈ (DivisorReductionMod k F l D).support ↔ ¬ ((l : ℤ) ∣ D V) := by
  rw [Finsupp.mem_support_iff, DivisorReductionMod, Finsupp.mapRange_apply, Ne,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem a3_holds : KummerExtensionDivisorDivisibility := by
  intro k F F₁ _ _ _ _ _ _ _ _ l hlp hlk hF h y hh0 _hnp hy hgen f D Dh hf hD hDh
  have : NeZero l := ⟨hlp.ne_zero⟩
  have hl0 : l ≠ 0 := hlp.ne_zero
  have hyi : IsIntegral F y :=
    ⟨Polynomial.X ^ l - Polynomial.C h, Polynomial.monic_X_pow_sub_C h hl0, by simp [hy]⟩
  have hF₁ : IsFunField k F₁ := isFunField_of_adjoin_simple_eq_top y hyi hgen hF
  have hval : ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ c : F, c ≠ 0 →
      ∃ n : ℤ, V.1.valuation c = V.1.valuation t ^ n := by
    intro V t ht c hc
    obtain ⟨Dc, hDc⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).2 c hc
    exact ⟨Dc V, hDc V t ht⟩
  have hf' : algebraMap F F₁ f ≠ 0 := (map_ne_zero _).2 hf
  constructor
  · rintro ⟨-, D₁, hD₁⟩ V hV
    rw [mem_support_divisorReductionMod_iff] at hV ⊢
    intro hlh
    obtain ⟨m, hm⟩ := hlh
    obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 V
    have ht0 : t ≠ 0 := ne_zero_of_isUnif₃ ht
    have hhm : V.1.valuation h = V.1.valuation t ^ ((l : ℤ) * m) := by
      rw [← hm]; exact hDh V t ht
    obtain ⟨W, hW⟩ := exists_place_over₂ (F₁ := F₁) V
    have hvals := exists_valuation_eq_zpow_of_dvd_order hl0 hlk h y hy hgen V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V) t ht
      (hval V t ht) m hhm W.1 hW
    have htW : W.1.valuation (algebraMap F F₁ t) < 1 := (valuation_lt_one_iff_algebraMap hW t).1 ht.1
    have htW0 : W.1.valuation (algebraMap F F₁ t) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ht0)
    have hunif : IsUnif W (algebraMap F F₁ t) := by
      refine ⟨htW, fun a ha => ?_⟩
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      obtain ⟨n, hn⟩ := hvals a ha0
      rw [hn] at ha ⊢
      have hp : 0 < W.1.valuation (algebraMap F F₁ t) := zero_lt_iff.2 htW0
      have h1 : 0 < n := by
        have : W.1.valuation (algebraMap F F₁ t) ^ n < W.1.valuation (algebraMap F F₁ t) ^ (0 : ℤ) := by
          rwa [zpow_zero]
        exact (zpow_lt_zpow_iff_right_of_lt_one₀ hp htW).1 this
      calc W.1.valuation (algebraMap F F₁ t) ^ n ≤ W.1.valuation (algebraMap F F₁ t) ^ (1 : ℤ) :=
            (zpow_le_zpow_iff_right_of_lt_one₀ hp htW).2 h1
        _ = _ := zpow_one _
    have e1 := hD₁ W _ hunif
    have e2 := valuation_algebraMap_eq_zpow hW ht0 (hD V t ht)
    rw [e2, Finsupp.smul_apply, smul_eq_mul] at e1
    have := zpow_injective_of_lt_one htW0 htW e1
    exact hV ⟨D₁ W, this⟩
  · intro hsub
    refine ⟨hf', ?_⟩
    obtain ⟨D₁, hD₁⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF₁).2 _ hf'
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hl0, eq_comm, map_eq_zero] at hy
      exact hh0 hy
    obtain ⟨Y, hY⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF₁).2 y hy0
    obtain ⟨D₂, hD₂⟩ := PadicSections.K.OrderOfKummerPower.div_of_dvd l (algebraMap F F₁ f) D₁ hD₁ (by
      intro W tW htW
      obtain ⟨V, hW⟩ := exists_place_under₂ hl0 h y hy hgen W
      obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 V
      have ht0 : t ≠ 0 := ne_zero_of_isUnif₃ ht
      obtain ⟨E, hE⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF₁).2 (algebraMap F F₁ t) ((map_ne_zero _).2 ht0)
      have htW0 : W.1.valuation tW ≠ 0 := (Valuation.ne_zero_iff _).2 (ne_zero_of_isUnif₃ htW)
      have hEt := hE W tW htW
      have hfW : D₁ W = E W * D V := by
        have e1 := hD₁ W tW htW
        rw [valuation_algebraMap_eq_zpow hW ht0 (hD V t ht), hEt, ← zpow_mul] at e1
        exact (zpow_injective_of_lt_one htW0 htW.1 e1).symm
      rw [hfW]
      by_cases hlD : (l : ℤ) ∣ D V
      · exact Dvd.dvd.mul_left hlD _
      · have hDh' : ¬ (l : ℤ) ∣ Dh V := by
          have := hsub ((mem_support_divisorReductionMod_iff D V).2 hlD)
          exact (mem_support_divisorReductionMod_iff Dh V).1 this
        have e3 : W.1.valuation (algebraMap F F₁ h) = W.1.valuation tW ^ (E W * Dh V) := by
          rw [valuation_algebraMap_eq_zpow hW ht0 (hDh V t ht), hEt, ← zpow_mul]
        have e4 : W.1.valuation (algebraMap F F₁ h) = W.1.valuation tW ^ (Y W * l) := by
          rw [← hy, map_pow, hY W tW htW, ← zpow_natCast, ← zpow_mul]
        have e5 := zpow_injective_of_lt_one htW0 htW.1 (e3.symm.trans e4)
        have hpr : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hlp
        have hdiv : (l : ℤ) ∣ E W * Dh V := ⟨Y W, by rw [e5, mul_comm]⟩
        rcases hpr.dvd_or_dvd hdiv with h1 | h1
        · exact Dvd.dvd.mul_right h1 _
        · exact absurd h1 hDh')
    refine ⟨D₂, ?_⟩
    rw [natCast_zsmul]
    exact hD₂

end G
end PadicSections
