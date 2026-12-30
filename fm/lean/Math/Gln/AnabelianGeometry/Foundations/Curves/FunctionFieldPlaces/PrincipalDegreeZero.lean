import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochZeroDivisor
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PrincipalDivisorDegreeZero₃

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_unif_zpow_le_zpow_iff {V : HPlace ka K} {t : K} (ht : IsUnif V t) (a b : ℤ) :
    V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  exact zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1

theorem valuation_unif_zpow_eq_zpow_iff {V : HPlace ka K} {t : K} (ht : IsUnif V t) (a b : ℤ) :
    V.1.valuation t ^ a = V.1.valuation t ^ b ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm ((valuation_unif_zpow_le_zpow_iff ht b a).1 h.ge) ((valuation_unif_zpow_le_zpow_iff ht a b).1 h.le)
  · rintro rfl; rfl

theorem deg_nonneg {D : HDiv ka K} (hD : 0 ≤ D) : 0 ≤ D.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => mul_nonneg (Finsupp.le_def.1 hD V) (Nat.cast_nonneg _)

theorem riemannRochSpace_eq_bot_of_deg_neg₄ (hF : IsFunField ka K) (D : HDiv ka K) (hD : D.deg < 0) : LSp D = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hf0
  have hL : InL D f := mem_riemannRochSpace_iff_inL₃.1 hf
  obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero ka K hF f hf0
  have hle : 0 ≤ E + D := by
    rw [Finsupp.le_def]
    intro V
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF V
    have h1 := hL V t ht
    rw [hE V t ht, valuation_unif_zpow_le_zpow_iff ht] at h1
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h2 := deg_nonneg hle
  rw [divisor_deg_add₁₅] at h2
  have h3 := deg_nonpos_of_isDivOf hF hf0 hE
  omega

theorem finrank_riemannRochSpace_zero₃ (hF : IsFunField ka K) : Module.finrank ka (LSp (0 : HDiv ka K)) = 1 := by
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  haveI := (hg.1 0).1
  have h1 := finrank_riemannRochSpace_zero_le_one hF
  have hmem : (1 : K) ∈ LSp (0 : HDiv ka K) := by
    rw [mem_riemannRochSpace_iff_inL₃]
    intro V t ht
    simp
  have hpos : 0 < Module.finrank ka (LSp (0 : HDiv ka K)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨1, hmem⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  omega

theorem deg_zero (hF : IsFunField ka K) (a : K) (D : HDiv ka K) (ha : a ≠ 0)
    (hD : IsDivOf ka K a D) : D.deg = 0 := by
  have h1 := deg_nonpos_of_isDivOf hF ha hD
  have hD' : IsDivOf ka K a⁻¹ (-D) := by
    intro V t ht
    rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
  have h2 := deg_nonpos_of_isDivOf hF (inv_ne_zero ha) hD'
  have : (-D).deg = - D.deg := (degHom ka K).map_neg D
  omega

end PrincipalDivisorDegreeZero₃
end G
end PadicSections
