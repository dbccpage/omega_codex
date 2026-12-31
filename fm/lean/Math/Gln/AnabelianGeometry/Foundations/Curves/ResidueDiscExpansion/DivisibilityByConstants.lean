import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.CoefficientReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.UniformizerOrderOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open PadicSections.B PadicSections.V

theorem discExpansionIsometry_of_unitReductionVanishing (hZ : DiscUnitReductionVanishing) (hK : ConstantsMemDiscRing) : DiscExpansionIsometry := by
  intro E _ O F _ _ Fb _ _ G W t io hH hg f c hc0
  obtain ⟨hE, hND, hRP, hW, ht, htu⟩ := hH
  have hio_c : ∀ c : O, io ⟨algebraMap E F (c : E), hK E O F Fb G W c⟩ = PowerSeries.C c :=
    fun c => hg.2.1 c _
  have hdisc : ∀ b : F, b ∈ G.A → (∀ V : HPlace E F, G.RedAt V W → b ∈ V.1) →
      b ∈ G.discRing2 W := by
    intro b hb hbV
    refine ⟨hb, ?_, hbV⟩
    have h1 : G.A.valuation b ≤ 1 := (G.A.valuation_le_one_iff _).2 hb
    rcases h1.lt_or_eq with h1 | h1
    · rw [Defs_red_mem G hb, (G.res_eq_zero ⟨b, hb⟩).2 h1]; exact W.1.zero_mem
    · exact (hZ E O F Fb hE G hND hRP W b hb h1 hbV).1
  have hinvV : ∀ (V : HPlace E F) (x : E), (algebraMap E F x)⁻¹ ∈ V.1 := fun V x => by
    rw [← map_inv₀]; exact V.2.1 _
  have hcE : (c : E) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hcF : algebraMap E F (c : E) ≠ 0 := (map_ne_zero _).2 hcE
  constructor
  · rintro ⟨b, hb, hfb⟩
    have hbV : ∀ V : HPlace E F, G.RedAt V W → b ∈ V.1 := by
      intro V hV
      have hf := f.2.2.2 V hV
      have : b = (algebraMap E F (c : E))⁻¹ * f := by rw [hfb, inv_mul_cancel_left₀ hcF]
      rw [this]
      exact V.1.mul_mem _ _ (hinvV V _) hf
    have hbd := hdisc b hb hbV
    refine ⟨io ⟨b, hbd⟩, ?_⟩
    have : f = ⟨algebraMap E F (c : E), hK E O F Fb G W c⟩ * ⟨b, hbd⟩ := Subtype.ext hfb
    rw [this, map_mul, hio_c, PowerSeries.smul_eq_C_mul]
  · rintro ⟨q, hq⟩
    have hfA : (f : F) ∈ G.A := f.2.1
    by_cases hf0 : (f : F) = 0
    · exact ⟨0, G.A.zero_mem, by rw [hf0, mul_zero]⟩
    have hcv : G.A.valuation (algebraMap E F (c : E)) ≠ 0 := (Valuation.ne_zero_iff _).2 hcF
    have hfv : G.A.valuation (f : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hf0
    by_cases hle : G.A.valuation (f : F) ≤ G.A.valuation (algebraMap E F (c : E))
    · refine ⟨(algebraMap E F (c : E))⁻¹ * f, ?_, by rw [mul_inv_cancel_left₀ hcF]⟩
      rw [← G.A.valuation_le_one_iff, map_mul, map_inv₀]
      calc (G.A.valuation (algebraMap E F (c : E)))⁻¹ * G.A.valuation (f : F)
          ≤ (G.A.valuation (algebraMap E F (c : E)))⁻¹ * G.A.valuation (algebraMap E F (c : E)) :=
            by gcongr
        _ = 1 := inv_mul_cancel₀ hcv
    exfalso
    rw [not_le] at hle
    obtain ⟨d, hd⟩ := G.val_surj f
    have hdA : algebraMap E F d ∈ G.A := by
      rw [← G.A.valuation_le_one_iff, ← hd, G.A.valuation_le_one_iff]; exact hfA
    have hdO : d ∈ O := (G.int_iff d).1 hdA
    have hdF : algebraMap E F d ≠ 0 := by
      intro h0; rw [h0, map_zero] at hd; exact hfv hd
    have hdE : d ≠ 0 := fun h0 => hdF (by rw [h0, map_zero])
    have hdv : G.A.valuation (algebraMap E F d) ≠ 0 := (Valuation.ne_zero_iff _).2 hdF
    set h := (algebraMap E F d)⁻¹ * (f : F) with hh
    have hhv : G.A.valuation h = 1 := by
      rw [hh, map_mul, map_inv₀, ← hd, inv_mul_cancel₀ hfv]
    have hhA : h ∈ G.A := (G.A.valuation_le_one_iff _).1 hhv.le
    have hhd := hdisc h hhA (fun V hV => V.1.mul_mem _ _ (hinvV V d) (f.2.2.2 V hV))
    let dO : O := ⟨d, hdO⟩
    have hfd : f = ⟨algebraMap E F (dO : E), hK E O F Fb G W dO⟩ * ⟨h, hhd⟩ :=
      Subtype.ext (mul_inv_cancel_left₀ hdF (f : F)).symm
    have hev : G.A.valuation (algebraMap E F (c / d)) < 1 := by
      rw [map_div₀, map_div₀, ← hd]
      calc G.A.valuation (algebraMap E F (c : E)) / G.A.valuation (f : F)
          < G.A.valuation (f : F) / G.A.valuation (f : F) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_lt_mul_of_pos_right hle (zero_lt_iff.2 (inv_ne_zero hfv))
        _ = 1 := div_self hfv
    have heA : algebraMap E F (c / d) ∈ G.A := (G.A.valuation_le_one_iff _).1 hev.le
    have heO : c / d ∈ O := (G.int_iff _).1 heA
    let eO : O := ⟨(c : E) / d, heO⟩
    have hce : c = dO * eO := Subtype.ext (by
      show (c : E) = d * ((c : E) / d)
      rw [mul_div_cancel₀ _ hdE])
    have hres_e : IsLocalRing.residue O eO = 0 := by
      have h1 := G.res_const _ heO
      rw [(G.res_eq_zero _).2 hev] at h1
      exact (FaithfulSMul.algebraMap_injective _ Fb) (by rw [← h1, map_zero])
    have hioh : io ⟨h, hhd⟩ = PowerSeries.C eO * q := by
      have h2 := hq
      rw [hfd, map_mul, hio_c, PowerSeries.smul_eq_C_mul, hce, map_mul, mul_assoc] at h2
      exact mul_left_cancel₀ (fun h0 => hdE (congrArg Subtype.val
        (PowerSeries.C_injective (h0.trans (map_zero _).symm)))) h2
    have hser := discExpansionReduction_holds E O F Fb G W t io ⟨hE, hND, hRP, hW, ht, htu⟩ hg ⟨h, hhd⟩
    have hz : ∀ i, IsLocalRing.residue O (PowerSeries.coeff i (io ⟨h, hhd⟩)) = 0 := fun i => by
      rw [hioh, PowerSeries.coeff_C_mul, map_mul, hres_e, zero_mul]
    have hle' : ∀ n : ℕ, W.1.valuation (G.red h) ≤ W.1.valuation (G.red t) ^ n := fun n => by
      have := hser n
      simpa [hz] using this
    have hred0 : G.red h ≠ 0 := by
      rw [Defs_red_mem G hhA]
      intro h0
      have := (G.res_eq_zero ⟨h, hhA⟩).1 h0
      rw [show ((⟨h, hhA⟩ : G.A) : F) = h from rfl, hhv] at this
      exact lt_irrefl _ this
    have : IsAlgClosed (IsLocalRing.ResidueField O) := hE.2.2.2.1
    obtain ⟨D, hD⟩ := (CBaseT_base (IsLocalRing.ResidueField O) Fb G.isFunField_reduction).2.2.1 _ hred0
    have h3 := hle' ((D W).toNat + 1)
    rw [hD W _ htu, ← zpow_natCast, RDiscZeroB_le W htu] at h3
    push_cast at h3
    have := Int.self_le_toNat (D W)
    omega

end K
end G
end PadicSections
