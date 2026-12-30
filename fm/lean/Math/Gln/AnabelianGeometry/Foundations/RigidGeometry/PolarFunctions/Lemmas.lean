import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.Statement
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem divisor_eq_of_degree_zero_holds : DivisorEqOfDegreeZero := by
  intro B L _ _ _ _ hF f D hf hD hle
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base B L hF
  obtain ⟨E, hE⟩ := hdiv f hf
  have hE0 : HDiv.deg E = 0 := PadicSections.K.deg_principal_eq_zero B L hF E ⟨f, hf, hE⟩
  have hge : ∀ W, D W ≤ E W := by
    intro W
    obtain ⟨t, ht⟩ := hu W
    have h1 := hle W t ht
    rw [hE W t ht] at h1
    have h0 : W.1.valuation t ≠ 0 := valuation_ne_zero_of_isUnif₄ ht
    exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) ht.1).1 h1
  have hF0 : HDiv.deg (E - D) = 0 := by rw [divisor_deg_sub₄, hE0, hD, sub_self]
  have hall : E - D = 0 := by
    unfold HDiv.deg at hF0
    rw [Finsupp.sum] at hF0
    simp only [hdeg1, Nat.cast_one, mul_one] at hF0
    have hnn : ∀ W ∈ (E - D).support, 0 ≤ (E - D) W := fun W _ => by
      rw [Finsupp.sub_apply]; exact sub_nonneg.2 (hge W)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hF0
    ext W
    by_cases hW : W ∈ (E - D).support
    · exact this W hW
    · simpa using hW
  have hED : E = D := sub_eq_zero.1 hall
  exact ⟨hf, hED ▸ hE⟩
end PadicSections.G.LocalCurveModels
