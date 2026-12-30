import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.RiemannRochMembership
noncomputable section
open Classical
namespace PadicSections.G.ResidueSpanTwo
open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem resid (V : HPlace k F) (hd : V.deg = 1) {x : F} (hx : x ∈ V.1) :
    ∃ c : k, V.1.valuation (x - algebraMap k F c) < 1 := by
  have h1 : Module.finrank k (V.ring ⧸ (V.max).comap V.ring.subtype) = 1 := hd
  let o : V.ring ⧸ (V.max).comap V.ring.subtype := Submodule.Quotient.mk ⟨1, V.1.one_mem⟩
  have ho : o ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    have : V.1.valuation (1 : F) < 1 := h
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' o ho).1 h1 (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  have h2 : V.1.valuation (c • (1 : F) - x) < 1 := hc
  refine ⟨c, ?_⟩
  rw [Valuation.map_sub_swap]
  rwa [Algebra.smul_def, mul_one] at h2

theorem span_two (V : HPlace k F) (hd : V.deg = 1) {t : F} (ht : IsUnif V t)
    (hdivF : ∀ a : F, a ≠ 0 → ∃ D : HDiv k F, IsDivOf k F a D)
    (hconst : ∀ a : F, (∀ Q : HPlace k F, a ∈ Q.1) → ∃ c : k, algebraMap k F c = a) :
    ∃ u : F, ∀ a : F, (∀ Q : HPlace k F, Q ≠ V → a ∈ Q.1) →
      V.1.valuation a ≤ V.1.valuation t ^ (-(1 : ℤ)) →
      ∃ c d : k, a = algebraMap k F c * u + algebraMap k F d := by
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hanti := zpow_right_strictAnti₀ (zero_lt_iff.2 ht0) ht.1
  by_cases hu : ∃ u : F, (∀ Q : HPlace k F, Q ≠ V → u ∈ Q.1) ∧ V.1.valuation u = V.1.valuation t ^ (-(1 : ℤ))
  · obtain ⟨u, hureg, huv⟩ := hu
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [map_zero] at huv; exact zpow_ne_zero _ ht0 huv.symm
    refine ⟨u, fun a hreg hle => ?_⟩
    have hau : a * u⁻¹ ∈ V.1 := (PadicSections.G.UniformizerUnderAutomorphism.le_iff V hu0).1 (huv ▸ hle)
    obtain ⟨c, hc⟩ := resid V hd hau
    have hc2 := ht.2 _ hc
    have he : a - algebraMap k F c * u = u * (a * u⁻¹ - algebraMap k F c) := by
      field_simp
    have heV : a - algebraMap k F c * u ∈ V.1 := by
      rw [← ValuationSubring.valuation_le_one_iff, he, map_mul, huv]
      calc V.1.valuation t ^ (-(1 : ℤ)) * V.1.valuation (a * u⁻¹ - algebraMap k F c)
          ≤ V.1.valuation t ^ (-(1 : ℤ)) * V.1.valuation t := mul_le_mul_right hc2 _
        _ = 1 := by rw [zpow_neg_one, inv_mul_cancel₀ ht0]
    obtain ⟨d, hd'⟩ := hconst (a - algebraMap k F c * u) (fun Q => by
      by_cases hQ : Q = V
      · exact hQ ▸ heV
      · exact Q.1.sub_mem (hreg Q hQ) (Q.1.mul_mem _ _ (Q.2.1 c) (hureg Q hQ)))
    exact ⟨c, d, by rw [hd']; ring⟩
  · refine ⟨0, fun a hreg hle => ?_⟩
    have haV : a ∈ V.1 := by
      by_contra haV
      have ha0 : a ≠ 0 := by rintro rfl; exact haV V.1.zero_mem
      obtain ⟨D, hD⟩ := hdivF a ha0
      have hva := hD V t ht
      have h1 : 1 < V.1.valuation a := by
        rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact haV
      have hr0 : D V < 0 := by
        by_contra h; push Not at h
        rw [hva, ← zpow_zero (V.1.valuation t)] at h1
        exact absurd (hanti.antitone h) (not_le.2 h1)
      have hr1 : -1 ≤ D V := by
        by_contra h; push Not at h
        rw [hva] at hle
        exact absurd (hanti h) (not_lt.2 hle)
      exact hu ⟨a, hreg, by rw [hva, show D V = -1 by omega]⟩
    obtain ⟨d, hd'⟩ := hconst a (fun Q => if hQ : Q = V then hQ ▸ haV else hreg Q hQ)
    exact ⟨0, d, by rw [hd']; ring⟩

end PadicSections.G.ResidueSpanTwo
