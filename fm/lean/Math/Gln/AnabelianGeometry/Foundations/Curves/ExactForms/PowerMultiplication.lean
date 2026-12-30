import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem exactForm_bound_mul {k F : Type} [Field k] [Field F] [Algebra k F]
    (H E : HDiv k F) (w : F) (hw : w ≠ 0) (hdw : dd (k := k) w = 0)
    (hE : IsDivOf k F w E) : HasExactFormDivisorGe H → HasExactFormDivisorGe (H + E) := by
  rintro ⟨g, hg, hF⟩
  have hmul : dd (k := k) (w * g) = w • dd (k := k) g := by
    show KaehlerDifferential.D k F (w * g) = w • KaehlerDifferential.D k F g
    have h0 : KaehlerDifferential.D k F w = 0 := hdw
    rw [Derivation.leibniz, h0, smul_zero, add_zero]
  refine ⟨w * g, ?_, ?_⟩
  · rw [hmul]; exact smul_ne_zero hw hg
  · intro V t ht
    obtain ⟨h, hh, hv⟩ := hF V t ht
    refine ⟨w * h, ?_, ?_⟩
    · rw [hmul, hh, smul_smul]
    · have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
      simp only [Finsupp.neg_apply, neg_neg, Finsupp.add_apply] at hv ⊢
      rw [map_mul, hE V t ht, zpow_add₀ ht0, mul_comm (V.1.valuation t ^ E V)]
      gcongr

theorem differential_pow_char₂ {k F : Type} [Field k] [Field F] [Algebra k F] (p : ℕ) [CharP F p]
    (x : F) : dd (k := k) (x ^ p) = 0 := by
  show KaehlerDifferential.D k F (x ^ p) = 0
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul]

theorem exactFormPthPowerInvariance_holds (p : ℕ) : ExactFormPthPowerInvariance p := by
  intro k F _ _ _ hS G Du u hu hD
  have : CharP k p := hS.2.1
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hpos : IsDivOf k F (u ^ p) ((p : ℤ) • Du) := by
    intro V t ht
    rw [Finsupp.smul_apply, smul_eq_mul, map_pow, hD V t ht, ← zpow_natCast, ← zpow_mul,
      mul_comm]
  have hneg : IsDivOf k F (u⁻¹ ^ p) (-((p : ℤ) • Du)) := by
    intro V t ht
    rw [Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, map_pow, map_inv₀, hD V t ht,
      ← zpow_neg, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  constructor
  · intro h
    have := exactForm_bound_mul (G + (p : ℤ) • Du) (-((p : ℤ) • Du)) (u⁻¹ ^ p)
      (pow_ne_zero _ (inv_ne_zero hu)) (differential_pow_char₂ p _) hneg h
    rwa [add_neg_cancel_right] at this
  · intro h
    exact exactForm_bound_mul G _ (u ^ p) (pow_ne_zero _ hu) (differential_pow_char₂ p _) hpos h

end G
end PadicSections
