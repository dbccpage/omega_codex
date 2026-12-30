import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.ResidueFieldAlgebraic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.ResidueTranscendenceDegree

noncomputable section

namespace PadicSections
namespace G

open Cardinal

theorem valuationSubring_le_total_of_le {K : Type} [Field K] (O V V' : ValuationSubring K) (h1 : O ≤ V) (h2 : O ≤ V') :
    V ≤ V' ∨ V' ≤ V := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, haV, haV'⟩ := SetLike.not_le_iff_exists.1 hc.1
  obtain ⟨b, hbV', hbV⟩ := SetLike.not_le_iff_exists.1 hc.2
  have ha0 : a ≠ 0 := fun h => haV' (h ▸ V'.zero_mem)
  have hb0 : b ≠ 0 := fun h => hbV (h ▸ V.zero_mem)
  rcases O.mem_or_inv_mem (a * b⁻¹) with h | h
  · apply haV'
    have : a = (a * b⁻¹) * b := by field_simp
    rw [this]; exact V'.mul_mem _ _ (h2 h) hbV'
  · apply hbV
    have : b = (a * b⁻¹)⁻¹ * a := by field_simp
    rw [this]; exact V.mul_mem _ _ (h1 h) haV

theorem grdRankOne_of_maximal {K : Type} [Field K] (O₁ : ValuationSubring K) (hne : O₁ ≠ ⊤)
    (hmax : ∀ V : ValuationSubring K, O₁ ≤ V → V ≠ ⊤ → V = O₁) : GrdRankOne O₁ := by
  refine ⟨hne, fun x hx y hy => ?_⟩
  by_contra hno
  push_neg at hno
  have hyO : (y : K) ∈ O₁ := y.2
  let V : ValuationSubring K :=
    { carrier := {z | ∃ n : ℕ, (y : K) ^ n * z ∈ O₁}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro z w ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : (y : K) ^ (n + m) * (z + w) = (y : K) ^ m * ((y : K) ^ n * z) + (y : K) ^ n * ((y : K) ^ m * w) := by
          ring
        rw [this]
        exact O₁.add_mem _ _ (O₁.mul_mem _ _ (O₁.pow_mem hyO _) hn) (O₁.mul_mem _ _ (O₁.pow_mem hyO _) hm)
      mul_mem' := by
        rintro z w ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : (y : K) ^ (n + m) * (z * w) = ((y : K) ^ n * z) * ((y : K) ^ m * w) := by ring
        rw [this]; exact O₁.mul_mem _ _ hn hm
      neg_mem' := by
        rintro z ⟨n, hn⟩
        exact ⟨n, by rw [mul_neg]; exact O₁.neg_mem _ hn⟩
      mem_or_inv_mem' := by
        intro z
        rcases O₁.mem_or_inv_mem z with h | h
        · exact Or.inl ⟨0, by simpa using h⟩
        · exact Or.inr ⟨0, by simpa using h⟩ }
  have hle : O₁ ≤ V := fun z hz => ⟨0, by simpa using hz⟩
  have hy0 : (y : K) ≠ 0 := by
    intro h0
    apply hno 1
    have : y = 0 := Subtype.ext h0
    rw [this, pow_one]; exact Ideal.zero_mem _
  have hVne : V ≠ ⊤ := by
    intro htop
    have hxV : (x : K)⁻¹ ∈ V := htop ▸ ValuationSubring.mem_top _
    obtain ⟨n, hn⟩ := hxV
    apply hno n
    have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, hn⟩, Subtype.ext ?_⟩
    show (y : K) ^ n * (x : K)⁻¹ * (x : K) = ((y ^ n : O₁) : K)
    rw [inv_mul_cancel_right₀ hx0]; push_cast; ring
  have hVO : V ≠ O₁ := by
    intro he
    have hyi : (y : K)⁻¹ ∈ V := ⟨1, by rw [pow_one, mul_inv_cancel₀ hy0]; exact O₁.one_mem⟩
    rw [he] at hyi
    apply (IsLocalRing.mem_maximalIdeal y).1 hy
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hyi⟩, Subtype.ext (mul_inv_cancel₀ hy0)⟩
  exact hVO (hmax V hle hVne)

theorem cardinal_toNat_lt_of_lt_aleph0 {a b : Cardinal} (h : a < b) (hb : b < ℵ₀) : a.toNat < b.toNat := by
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hb
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 (h.trans hb)
  simp only [Cardinal.toNat_natCast]
  exact_mod_cast h

theorem cardinal_toNat_le_of_le_natCast {a : Cardinal} {n : ℕ} (h : a ≤ n) : a.toNat ≤ n := by
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  simp only [Cardinal.toNat_natCast]
  exact_mod_cast h

end G
end PadicSections
