import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.StabilizerFixesRoot
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.KummerCharacter

noncomputable section

namespace PadicSections
namespace K
namespace KummerRootMembership

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]

theorem kummer_root_mem_proP_extension [IsAlgClosed Om] [CharZero Om] (p : ℕ) (hp : p.Prime)
    (halg : Algebra.IsAlgebraic F E) (hU : ∀ V : B.HPlace Om F, ∃ t : F, B.IsUnif V t)
    (hD1 : ∀ V : B.HPlace Om F, V.deg = 1) (k : ℕ) (h : F) (D : B.HDiv Om F) (hh : h ≠ 0)
    (hD : B.IsDivOf Om F h ((p ^ k) • D)) (w : E) (hw : w ^ (p ^ k) = algebraMap F E h) :
    w ∈ S3M Om F E p := by
  have hn : 0 < p ^ k := pow_pos hp.pos k
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne', eq_comm, map_eq_zero] at hw; exact hh hw
  have hstab : ∀ W ∈ S3Over Om F E,
      S3Stab F E W ≤ (KummerCharacterOfRoot.chi (Om := Om) (p ^ k) hn h w hw0 hw).ker := by
    intro W hW σ hσ
    rw [KummerCharacterOfRoot.mem_ker]
    obtain ⟨V, hV⟩ := PlaceBelowLocalPower.place W hW
    obtain ⟨t, ht⟩ := hU V
    obtain ⟨b, c, hb, hc, hlt⟩ := PlaceBelowLocalPower.exists_div_pow_sub_const_valuation_lt_one V t ht (hD1 V) (p ^ k) h D hD
    exact StabilizerFixesKummerRoot.stab_fix W hW σ hσ (p ^ k) hn h hh w hw b c hb hc
      (PlaceBelowLocalPower.lt_up V.1 W hV _ hlt)
  have hpq : IsProPQuotient p (KummerCharacterOfRoot.chi (Om := Om) (p ^ k) hn h w hw0 hw).ker := by
    intro U _ _ hHU
    have h1 : U.index ∣ p ^ k :=
      (Subgroup.index_dvd_of_le hHU).trans (KummerCharacterOfRoot.ker_index (p ^ k) hn h w hw0 hw)
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 h1
    exact ⟨i, hi⟩
  have hle : S3N Om F E p ≤ (KummerCharacterOfRoot.chi (Om := Om) (p ^ k) hn h w hw0 hw).ker :=
    iInf₂_le _ ⟨MonoidHom.normal_ker _,
      Subgroup.isClosed_of_isOpen _ (KummerCharacterOfRoot.ker_open halg (p ^ k) hn h w hw0 hw), hstab, hpq⟩
  change w ∈ IntermediateField.fixedField (S3N Om F E p)
  rw [IntermediateField.mem_fixedField_iff]
  intro τ hτ
  exact (KummerCharacterOfRoot.mem_ker (p ^ k) hn h w hw0 hw τ).1 (hle hτ)

end KummerRootMembership
end K
end PadicSections

end
