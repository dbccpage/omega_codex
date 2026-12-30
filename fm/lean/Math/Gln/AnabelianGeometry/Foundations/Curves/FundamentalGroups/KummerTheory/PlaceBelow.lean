import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs

noncomputable section

namespace PadicSections
namespace K
namespace PlaceBelowLocalPower

theorem place {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (W : ValuationSubring E) (hW : W ∈ S3Over Om F E) :
    ∃ V : B.HPlace Om F, ∀ a : F, a ∈ V.1 ↔ algebraMap F E a ∈ W := by
  refine ⟨⟨W.comap (algebraMap F E), fun c => ?_, ?_⟩, fun a => ValuationSubring.mem_comap⟩
  · rw [ValuationSubring.mem_comap]; exact hW.1 c
  · obtain ⟨a, ha⟩ := hW.2
    intro htop
    apply ha
    have : a ∈ W.comap (algebraMap F E) := by rw [htop]; exact ValuationSubring.mem_top a
    rwa [ValuationSubring.mem_comap] at this

theorem resid {Om F : Type} [Field Om] [Field F] [Algebra Om F] (V : B.HPlace Om F)
    (hd : V.deg = 1) (s : F) (hs : V.1.valuation s = 1) :
    ∃ c : Om, c ≠ 0 ∧ V.1.valuation (s - algebraMap Om F c) < 1 := by
  have hs' : s ∈ V.1 := (V.1.valuation_le_one_iff s).1 hs.le
  have h1 : (1 : F) ∈ V.1 := V.1.one_mem
  let q := Submodule.Quotient.mk (p := (V.max).comap V.ring.subtype)
  have hq1 : q (⟨1, h1⟩ : V.ring) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    have : V.1.valuation 1 < 1 := h0
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hq1).1 hd (q ⟨s, hs'⟩)
  have hmem : (⟨s, hs'⟩ - c • ⟨1, h1⟩ : V.ring) ∈ (V.max).comap V.ring.subtype := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    change q ⟨s, hs'⟩ - c • q ⟨1, h1⟩ = 0
    rw [hc, sub_self]
  rw [Submodule.mem_comap] at hmem
  have hlt : V.1.valuation (s - c • (1 : F)) < 1 := hmem
  rw [Algebra.smul_def, mul_one] at hlt
  refine ⟨c, ?_, hlt⟩
  rintro rfl
  rw [map_zero, sub_zero, hs] at hlt
  exact lt_irrefl _ hlt

theorem exists_div_pow_sub_const_valuation_lt_one {Om F : Type} [Field Om] [Field F] [Algebra Om F] (V : B.HPlace Om F)
    (t : F) (ht : B.IsUnif V t) (hd : V.deg = 1) (n : ℕ) (h : F)
    (D : B.HDiv Om F) (hD : B.IsDivOf Om F h (n • D)) :
    ∃ (b : F) (c : Om), b ≠ 0 ∧ c ≠ 0 ∧ V.1.valuation (h / b ^ n - algebraMap Om F c) < 1 := by
  have hvt : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hvt (map_zero _)
  set b : F := t ^ (D V) with hb
  have hb0 : b ≠ 0 := zpow_ne_zero _ ht0
  have heq : V.1.valuation h = V.1.valuation (b ^ n) := by
    rw [hD V t ht, map_pow, hb, map_zpow₀, ← zpow_natCast, ← zpow_mul, Finsupp.smul_apply,
      nsmul_eq_mul]
    congr 1
    ring
  have hs : V.1.valuation (h / b ^ n) = 1 := by
    rw [map_div₀, heq, div_self]
    rw [map_pow]; exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb0)
  obtain ⟨c, hc, hlt⟩ := resid V hd _ hs
  exact ⟨b, c, hb0, hc, hlt⟩

theorem lt_up {F E : Type} [Field F] [Field E] [Algebra F E] (V : ValuationSubring F)
    (W : ValuationSubring E) (hVW : ∀ a : F, a ∈ V ↔ algebraMap F E a ∈ W) (x : F)
    (hx : V.valuation x < 1) : W.valuation (algebraMap F E x) < 1 := by
  have vlt : ∀ {K : Type} [Field K] (A : ValuationSubring K) (a : K),
      A.valuation a < 1 ↔ (a = 0 ∨ a⁻¹ ∉ A) := by
    intro K _ A a
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, false_or]
      rw [← A.valuation_le_one_iff, map_inv₀, not_le]
      have h0 : 0 < A.valuation a := by
        rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ha
      exact (one_lt_inv₀ h0).symm
  rw [vlt] at hx ⊢
  rcases hx with h | h
  · left; rw [h, map_zero]
  · right; rwa [← map_inv₀, ← hVW]

end PlaceBelowLocalPower
end K
end PadicSections

end
