import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace K
namespace KummerKernelProP

open ConstantRootsOfUnity

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]

theorem inKummerKernel_of [IsAlgClosed Om] [CharZero Om] [IsGalois F E] (p : ℕ) (hp : p.Prime)
    (hConst : ∀ q : F, B.InL (0 : B.HDiv Om F) q → q ∈ Set.range (algebraMap Om F))
    (k : ℕ) (h : F) (D : B.HDiv Om F) (w : S3M Om F E p) (hh : h ≠ 0)
    (hD : B.IsDivOf Om F h ((p ^ k) • D)) (hw : w ^ (p ^ k) = algebraMap F (S3M Om F E p) h) :
    ((∀ σ : MaximalProPGaloisGroup Om F E p, σ w = w) ↔ D ∈ B.Prin Om F) := by
  have hn : 0 < p ^ k := pow_pos hp.pos k
  have hval : ∀ (b : F) (V : B.HPlace Om F) (t : F), B.IsUnif V t → B.IsDivOf Om F b D →
      V.1.valuation h = V.1.valuation (b ^ (p ^ k)) := by
    intro b V t ht hb
    rw [hD V t ht, map_pow, hb V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast,
      ← zpow_mul]
    congr 1
    ring
  constructor
  · intro hσ
    obtain ⟨b, hb⟩ := S3Base.fixed (Om := Om) (F := F) (E := E) p w hσ
    have hbn : b ^ (p ^ k) = h := by
      apply (algebraMap F (S3M Om F E p)).injective
      rw [map_pow, ← hb, hw]
    have hb0 : b ≠ 0 := by
      rintro rfl; rw [zero_pow hn.ne'] at hbn; exact hh hbn.symm
    refine ⟨b, hb0, fun V t ht => ?_⟩
    apply eq_of_pow_eq_pow_linearOrdered _ _ (p ^ k) hn.ne'
    rw [← map_pow, hbn, hD V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  · intro hPr
    obtain ⟨b, hb0, hbD⟩ : ∃ f : F, f ≠ 0 ∧ B.IsDivOf Om F f D := hPr
    have hq : B.InL (0 : B.HDiv Om F) (h / b ^ (p ^ k)) := by
      intro V t ht
      rw [Finsupp.zero_apply, neg_zero, zpow_zero, map_div₀, hval b V t ht hbD]
      have : V.1.valuation (b ^ (p ^ k)) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb0)
      rw [div_self this]
    obtain ⟨c, hc⟩ := hConst _ hq
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hn
    set g' : F := algebraMap Om F γ with hg'
    have hhq : h = b ^ (p ^ k) * g' ^ (p ^ k) := by
      rw [hg', ← map_pow, hγ, hc]
      field_simp
    have hg0 : g' ≠ 0 := by
      rintro h0; rw [h0, zero_pow hn.ne', mul_zero] at hhq; exact hh hhq
    set B0 : S3M Om F E p := algebraMap F (S3M Om F E p) (b * g') with hB0
    have hB0ne : B0 ≠ 0 := (map_ne_zero _).2 (mul_ne_zero hb0 hg0)
    have hζ : (w / B0) ^ (p ^ k) = 1 := by
      rw [div_pow, hw, hB0, ← map_pow, mul_pow, ← hhq, div_self]
      exact (map_ne_zero _).2 hh
    obtain ⟨c1, hc1⟩ := rootConst ((algebraMap F (S3M Om F E p)).comp (algebraMap Om F))
      (p ^ k) hn _ hζ
    have hwa : w = algebraMap F (S3M Om F E p) (algebraMap Om F c1 * (b * g')) := by
      rw [map_mul, ← hB0]
      have : (algebraMap F (S3M Om F E p)) (algebraMap Om F c1) = w / B0 := hc1
      rw [this, div_mul_cancel₀ _ hB0ne]
    intro σ
    rw [hwa]
    exact σ.commutes _

end KummerKernelProP
end K
end PadicSections

end
