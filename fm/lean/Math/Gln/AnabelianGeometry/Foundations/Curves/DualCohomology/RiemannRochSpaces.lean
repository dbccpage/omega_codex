import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.VanishingRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_LSp_iff_inL {D : HDiv k F} {f : F} : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun x _ => InL D x) (fun x hx => hx) ?_ ?_ ?_ hf
    · intro V t _; simp
    · intro x y _ _ hx hy V t ht
      exact (V.1.valuation.map_add _ _).trans (max_le (hx V t ht) (hy V t ht))
    · intro c x _ hx V t ht
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hx V t ht)
  · intro h; exact Submodule.subset_span h

theorem inL_mono_divisor {D D' : HDiv k F} (hD : D ≤ D') {f : F} (hf : InL D f) : InL D' f := by
  intro V t ht
  refine (hf V t ht).trans ?_
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le
    (neg_le_neg (hD V))

theorem LSp_mono_divisor {D D' : HDiv k F} (hD : D ≤ D') : LSp D ≤ LSp D' := fun f hf =>
  mem_LSp_iff_inL.2 (inL_mono_divisor hD (mem_LSp_iff_inL.1 hf))

theorem LSp_eq_bot_of_deg_neg₂ [IsAlgClosed k] (hE : IsFunField k F) {X : HDiv k F}
    (hX : X.deg < 0) : LSp X = ⊥ := by
  have hb := PadicSections.V.CBaseT_base k F hE
  rw [LSp, Submodule.span_eq_bot]
  intro f hf
  by_contra h0
  obtain ⟨Df, hDf⟩ := hb.2.2.1 f h0
  have hd0 : Df.deg = 0 := principalDivisorDegreeZeroAlgClosed_holds k F hE Df ⟨f, h0, hDf⟩
  have hpos : (0 : HDiv k F) ≤ Df + X := by
    refine Finsupp.le_def.2 fun V => ?_
    obtain ⟨t, ht⟩ := hb.2.1 V
    have h1 := hf V t ht
    rw [hDf V t ht] at h1
    have := (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).1 h1
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have := deg_nonneg_of_effective hb.2.2.2.2.2.1 hpos
  rw [divisor_deg_add₂] at this
  omega

theorem nonneg_of_isGenus [IsAlgClosed k] (hE : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) :
    0 ≤ g := by
  have hb := PadicSections.V.CBaseT_base k F hE
  have h := (hg.1 0).2
  rw [hb.2.2.2.1, divisor_deg_zero] at h
  push_cast at h
  omega

theorem finrank_riemannRochSpace_of_large_deg [IsAlgClosed k] (hE : IsFunField k F) {g : ℤ} (hg : IsGenus k F g)
    (H : HDiv k F) (hH : 2 * g - 2 < H.deg) :
    (Module.finrank k (LSp H) : ℤ) = H.deg + 1 - g := by
  have hg0 := nonneg_of_isGenus hE hg
  have hgn : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg hg0
  have hg' : IsGenus k F (g.toNat : ℕ) := by rw [hgn]; exact hg
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_by_repartitions k F hE g.toNat hg'
  rw [hgn] at hK
  have hb := PadicSections.V.CBaseT_base k F hE
  have h0 := hK 0
  have h1 := hK K
  rw [sub_zero, divisor_deg_zero, hb.2.2.2.1] at h0
  rw [sub_self, hb.2.2.2.1] at h1
  have hKd : K.deg = 2 * g - 2 := by push_cast at h0 h1; omega
  have hbot : LSp (K - H) = ⊥ := LSp_eq_bot_of_deg_neg₂ hE (by rw [divisor_deg_sub₂]; omega)
  have h2 := hK H
  rw [hbot, finrank_bot] at h2
  push_cast at h2
  omega

end G
end PadicSections
