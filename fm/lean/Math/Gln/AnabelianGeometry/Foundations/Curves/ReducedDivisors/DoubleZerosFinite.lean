import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.RegularForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.FiniteDimension

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_finset_divisor_sub_const_le_one (hF : IsFunField k F) (h : F) (hdh : KaehlerDifferential.D k F h ≠ 0) :
    ∃ T0 : Finset (HPlace k F), ∀ V, V ∉ T0 → ∀ (c : k) (R : HDiv k F),
      IsDivOf k F (h - algebraMap k F c) R → R V ≤ 1 := by
  obtain ⟨⟨g, hg⟩, hunif, hdiv, -, -, -, hΩ⟩ := CBaseT_base k F hF
  obtain ⟨K0, ω, hω0, hFI, -, -⟩ := riemannRoch_form_divisor k F hF g hg
  obtain ⟨w, hw⟩ := (finrank_eq_one_iff_of_nonzero' ω hω0).1 hΩ (KaehlerDifferential.D k F h)
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_smul] at hw; exact hdh hw.symm
  obtain ⟨W, hW⟩ := hdiv w hw0
  classical
  refine ⟨K0.support ∪ W.support, fun V hV c R hR => ?_⟩
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hV
  obtain ⟨hK0V, hWV⟩ := hV
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs⟩ := hunif V
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V s hs
  obtain ⟨u, hu, hc⟩ := laurentExpansion_auxiliary_holds k F hF V s φ hφ (h - algebraMap k F c)
  have hcoeff := (le_divisor_iff_coeff_eq_zero hφ hR 2).1 (by omega)
  have hu1 : V.1.valuation u ≤ V.1.valuation s ^ (1 : ℤ) :=
    (valuation_le_zpow_iff_coeff_eq_zero₂ hφ u 1).2 fun n hn => by rw [hc n, hcoeff (n + 1) (by omega), mul_zero]
  have hFI0 : O.FormIn (-K0) ω := (hFI (-K0)).2 le_rfl
  obtain ⟨a, ha, hav⟩ := hFI0 V s hs
  simp only [Finsupp.neg_apply, neg_neg, hK0V, zpow_zero] at hav
  have hnot : ¬ V.1.valuation a < 1 := by
    intro hal
    have hFI1 : O.FormIn (-K0 - Finsupp.single V 1) ω := by
      intro V' t' ht'
      by_cases e : V' = V
      · subst e
        obtain ⟨b, hb, hbv⟩ := differential_regular_of_regular laurentExpansion_at_places laurentExpansion_auxiliary_holds hF V' t' ht' s hs.1.le
        refine ⟨a * b, ?_, ?_⟩
        · rw [ha]; change a • O.dd s = _; rw [hb, smul_smul]
        · simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0V]
          rw [show -(-(0 : ℤ) - 1) = 1 by norm_num, zpow_one, map_mul]
          calc V'.1.valuation a * V'.1.valuation b ≤ V'.1.valuation a * 1 := mul_le_mul' le_rfl hbv
            _ = V'.1.valuation a := mul_one _
            _ ≤ V'.1.valuation t' := ht'.2 a hal
      · obtain ⟨a', ha', hav'⟩ := hFI0 V' t' ht'
        refine ⟨a', ha', ?_⟩
        have h0 : (Finsupp.single V (1 : ℤ)) V' = 0 := by
          rw [Finsupp.single_apply]; exact if_neg (fun h' => e h'.symm)
        rw [Finsupp.sub_apply, h0, sub_zero]
        exact hav'
    have := (hFI _).1 hFI1 V
    simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same] at this
    omega
  have hva : V.1.valuation a = 1 := le_antisymm hav (not_lt.1 hnot)
  have hds : KaehlerDifferential.D k F s ≠ 0 := Z.uniformizerDifferentialNeZero_of_riemannRoch₂ riemannRoch_form_divisor k F hF V s hs
  have hdd : KaehlerDifferential.D k F (h - algebraMap k F c) = KaehlerDifferential.D k F h := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hue : u = w * a := by
    have e1 : u • KaehlerDifferential.D k F s = (w * a) • KaehlerDifferential.D k F s := by
      change u • O.dd s = (w * a) • O.dd s
      rw [← hu]; change KaehlerDifferential.D k F (h - algebraMap k F c) = _
      rw [hdd, ← hw, ha, smul_smul]
    have e2 : (u - w * a) • KaehlerDifferential.D k F s = 0 := by rw [sub_smul, e1, sub_self]
    rcases smul_eq_zero.1 e2 with e3 | e3
    · exact sub_eq_zero.1 e3
    · exact absurd e3 hds
  have hvw : V.1.valuation w = 1 := by rw [hW V s hs, hWV, zpow_zero]
  rw [hue, map_mul, hvw, hva, one_mul, zpow_one] at hu1
  exact absurd (lt_of_le_of_lt hu1 hs.1) (lt_irrefl _)

end G
end PadicSections
