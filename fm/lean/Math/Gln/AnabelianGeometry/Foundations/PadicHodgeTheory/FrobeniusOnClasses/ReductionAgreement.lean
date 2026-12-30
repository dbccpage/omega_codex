import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.CoverFrobenius
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.FixedConstants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.FrobeniusApproximation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem tilt_agrees_reduction_holds : TiltAgreesReduction := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U c
  have : CharP κ l := (U.xt.1 (X.w 0).1).2.1
  have : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have hT := Y.tt.1
  have : IsUltrametricDist B := hT.ul.1.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hck := mem_and_norm_le_one_of_mem_integerSubring₂ c.2
  have hk2 := k.2
  have halg : IsAlgebraic ℚ_[l] (c : ℂ_[l]) :=
    (IntermediateField.isAlgebraic_iff (x := (⟨c, hck.1⟩ : k.1))).1 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨c0, hc0⟩ := (b.ok.2.2.2 _).2 halg
  have hc0O : c0 ∈ b.O := (b.ok.2.2.1 c0).2 (by rw [hc0]; exact hck.2)
  set x0 : B := algebraMap κ B (b.r ⟨c0, hc0O⟩)
  have hrd : U.rd c = x0 := by
    have := U.xt.2.1 ⟨c0, hc0O⟩
    simp only at this; rw [hc0] at this; exact this
  have hsh : ‖Y.sh x0 - c‖ < 1 := by
    have := (hT.ul.2.2.2.2 ⟨c0, hc0O⟩).1
    simp only at this; rw [hc0] at this; exact this
  have hshn : ‖Y.sh x0‖ ≤ 1 := by
    have e : Y.sh x0 = (Y.sh x0 - c) + c := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsh.le hck.2)
  have hx0 : ‖x0‖ ≤ 1 := by rw [← (hT.iv.1 x0).1]; exact hshn
  have h1 : ‖Y.fl (Y.sh x0) - x0‖ ≤ ρ := (hT.iv.1 x0).2 hx0
  have h2 : ‖Y.fl c - Y.fl (Y.sh x0)‖ ≤ max ‖(c : ℂ_[l]) - Y.sh x0‖ ρ := by
    refine approximateHom_norm_sub_le_max₂ hT.ul.2.2.2.1 hck.2 ?_
    rw [norm_sub_rev]; exact hsh.le
  have hlt : ‖Y.fl c - x0‖ < 1 := by
    have e : Y.fl c - x0 = (Y.fl c - Y.fl (Y.sh x0)) + (Y.fl (Y.sh x0) - x0) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt h2 (max_lt ?_ hρ1)) (lt_of_le_of_lt h1 hρ1))
    rw [norm_sub_rev]; exact hsh
  have hfix : x0 ^ l ^ (2 * f) = x0 := by
    have := ringHom_pow_prime_pow_eq_self P U.C.ι c
    rw [U.xt.2.2.1 c, hrd] at this; exact this
  have hcs := (P.cs ⟨c, hck.1⟩).2.2.2.2.1 hck.2
  rw [hrd]
  exact norm_sub_le_of_frobenius_fixed (by have := P.ul.2.1; omega) hT.ul.2.2.2.1 hρ1 hck.2
    (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hck.2) hcs.2.2 hfix hlt
end PadicSections.G.LocalCurveModels
