import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.ReductionOfPlaces

noncomputable section

namespace PadicSections
namespace V

open B

theorem TowRedPtC_res {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hl : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)
  obtain ⟨P, hPm, hPd, hPmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hdeg : (P.map (algebraMap O K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hinj, hPd]
    exact fun h => hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 h)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hα
  have hint : IsIntegral O α := ⟨P, hPmon, hα⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : Polynomial.eval y P = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    exact hα
  rw [← hPm, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

section
variable {L : Type} [Field L] {q : ℕ} [Fact q.Prime] (j : AlgebraicClosure L →+* PadicAlgCl q)
  {O : ValuationSubring (AlgebraicClosure L)}

theorem TowRedPtC_ne_top (hO : IsClosureValuationRingOfEmbedding j O) : O ≠ ⊤ := by
  intro h
  have hm : ((q : AlgebraicClosure L))⁻¹ ∈ O := h ▸ ValuationSubring.mem_top _
  have e : (q : PadicAlgCl q) = ((q : ℚ_[q]) : PadicAlgCl q) :=
    (map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)) q).symm
  rw [hO, map_inv₀, map_natCast, norm_inv, e, PadicAlgCl.norm_extends, Padic.norm_p, inv_inv] at hm
  have : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  linarith

theorem TowRedPtC_norm_pos (a : AlgebraicClosure L) (ha : a ≠ 0) : 0 < ‖j a‖ :=
  norm_pos_iff.2 ((map_ne_zero_iff j j.injective).2 ha)

theorem embeddingValuationRing_rankOne (hO : IsClosureValuationRingOfEmbedding j O) : ∀ x : O, x ≠ 0 →
    ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x} := by
  intro x hx y hy
  have hx' : (x : AlgebraicClosure L) ≠ 0 := fun h => hx (Subtype.ext h)
  have hxn := TowRedPtC_norm_pos j _ hx'
  have hyO : ‖j y‖ ≤ 1 := (hO _).1 y.2
  have hyn : ‖j y‖ < 1 := by
    by_contra hc
    have h1 : ‖j y‖ = 1 := le_antisymm hyO (not_lt.1 hc)
    have hy0 : (y : AlgebraicClosure L) ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hinv : (y : AlgebraicClosure L)⁻¹ ∈ O := by
      rw [hO, map_inv₀, norm_inv, h1, inv_one]
    apply (IsLocalRing.mem_maximalIdeal _).1 hy
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hy0)⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxn hyn
  have hc : (y : AlgebraicClosure L) ^ n / x ∈ O := by
    rw [hO, map_div₀, map_pow, norm_div, norm_pow]
    exact (div_le_one hxn).2 hn.le
  refine ⟨n, (Ideal.mem_span_singleton' ).2 ⟨⟨_, hc⟩, Subtype.ext ?_⟩⟩
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  exact div_mul_cancel₀ _ hx'

end

theorem TowRedPtC_closed : PadicEmbeddingResidueAlgClosed := by
  intro L _ _ q _ j O hO
  exact ⟨inferInstance, inferInstance, TowRedPtC_ne_top j hO, TowRedPtC_res O, embeddingValuationRing_rankOne j hO⟩

theorem TowRedPtC_redPt (hRP : Api_RedPlace5.{0}) : DegreeOnePlaceReducesUniquely :=
  TowRedPt_redPt hRP TowRedPtC_closed

end V
end PadicSections
