import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.ProductInequality
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem caseB (k : FinitePadicSubfield l) {f : F} {c r : Ω} (hc : c ∈ b.O) (hr : ‖b.j r‖ < 1) (hr0 : r ≠ 0)
    {V : ValuationSubring F} (hV : LiesOverGaussPoint₂ b ((f - algebraMap Ω F c) / algebraMap Ω F r) V) :
    ∃ g ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})),
      (∀ W, LiesOverGaussPoint₂ b f W → LiesOverGaussPoint₂ b g W) ∧ LiesOverGaussPoint₂ b g V := by
  have hΩ : IsAlgClosed Ω := LtL_algClosed b
  obtain ⟨P, hPm, -, hPc, hPk⟩ := exists_monic_root_coeff_mem (b := b) k c
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hcs : c ∈ P.roots := (Polynomial.mem_roots hP0).2 hPc
  have hsplit : P = (P.roots.map fun a => X - C a).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hPm
  have hPfe : P.eval₂ (algebraMap Ω F) f = (P.roots.map fun a => f - algebraMap Ω F a).prod := by
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  set s := P.roots with hs
  set Pf := P.eval₂ (algebraMap Ω F) f with hPf
  set γW := (s.map fun a => if a ∈ b.O then (1 : Ω) else -a).prod with hγW
  set γV := (s.map fun a => if ‖b.j (c - a)‖ ≤ ‖b.j r‖ then r else c - a).prod with hγV
  have hγW0 : γW ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.1 h0
    split_ifs at ha with h1
    · exact one_ne_zero ha
    · exact h1 (by rw [neg_eq_zero] at ha; rw [ha]; exact b.O.zero_mem)
  have hγV0 : γV ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.1 h0
    split_ifs at ha with h1
    · exact hr0 ha
    · exact h1 (by rw [ha, map_zero, norm_zero]; exact norm_nonneg _)
  have hlt : ‖b.j γV‖ < ‖b.j γW‖ := ineq hc hr s hcs
  obtain ⟨N, μ1, μ2, hN, hμ10, hμ20, hk1, hk2, hn1, hn2⟩ := exists_norm_eq_pow_mem (b := b) k γW γV hγW0 hγV0
  have hnW0 : ‖b.j γW‖ ≠ 0 := norm_ne_zero_iff.2 ((_root_.map_ne_zero _).2 hγW0)
  have hnV0 : ‖b.j γV‖ ≠ 0 := norm_ne_zero_iff.2 ((_root_.map_ne_zero _).2 hγV0)
  have hlt' : ‖b.j γV‖ ^ N < ‖b.j γW‖ ^ N := pow_lt_pow_left₀ hlt (norm_nonneg _) hN.ne'
  have hA1 : algebraMap Ω F μ1 ≠ 0 := (_root_.map_ne_zero _).2 hμ10
  refine ⟨Pf ^ N * (algebraMap Ω F μ1)⁻¹ + algebraMap Ω F μ2 * (Pf ^ N)⁻¹, ?_, ?_, ?_⟩
  · have hPm' := ev_mem (b := b) k f P hPk
    have h1 : algebraMap Ω F μ1 ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})) :=
      Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨μ1, hk1, rfl⟩)
    have h2 : algebraMap Ω F μ2 ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})) :=
      Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨μ2, hk2, rfl⟩)
    exact add_mem (mul_mem (pow_mem hPm' N) (inv_mem h1)) (mul_mem h2 (inv_mem (pow_mem hPm' N)))
  · intro W hW
    obtain ⟨Q, e, hQ, hQd, he, hp⟩ := prod_linear_factors_eq_unit_disc_form hW s
    have hQd' : 0 < Q.natDegree := by
      rw [hQd]; exact Multiset.card_pos_iff_exists_mem.2 ⟨c, Multiset.mem_filter.2 ⟨hcs, hc⟩⟩
    have hz : LiesOverGaussPoint₂ b (Q.eval₂ (ArtinSchreierPicard.up b.O) f * e) W := Gs_mul_of_valuation_sub_one_lt (liesOverGaussPoint_eval_monic hW Q hQ hQd') he
    have hzN := liesOverGaussPoint_pow hz hN
    have hz0 : (Q.eval₂ (ArtinSchreierPicard.up b.O) f * e) ^ N ≠ 0 := by
      intro h0; have := val1 hzN; rw [h0, map_zero] at this; exact zero_ne_one this
    have hν : ‖b.j (γW ^ N / μ1)‖ = 1 := by
      rw [map_div₀, norm_div, map_pow, norm_pow, hn1, div_self (pow_ne_zero _ hnW0)]
    have hν2 : ‖b.j (μ2 / γW ^ N)‖ < 1 := by
      rw [map_div₀, norm_div, map_pow, norm_pow, hn2]
      exact (div_lt_one (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnW0)) N)).2 hlt'
    have h1 := gaussValuation_unit_mul hzN (div_ne_zero (pow_ne_zero _ hγW0) hμ10) (norm_le_one_iff.1 hν.le)
      (norm_le_one_iff.1 (by rw [map_inv₀, norm_inv, hν, inv_one]))
    have hPN : Pf = algebraMap Ω F γW * (Q.eval₂ (ArtinSchreierPicard.up b.O) f * e) := by
      show Pf = _
      rw [hPfe, hp]; ring
    have hAW : algebraMap Ω F γW ≠ 0 := (_root_.map_ne_zero _).2 hγW0
    refine pert h1 ?_
    have eq : Pf ^ N * (algebraMap Ω F μ1)⁻¹ + algebraMap Ω F μ2 * (Pf ^ N)⁻¹ -
        algebraMap Ω F (γW ^ N / μ1) * (Q.eval₂ (ArtinSchreierPicard.up b.O) f * e) ^ N =
        algebraMap Ω F (μ2 / γW ^ N) * ((Q.eval₂ (ArtinSchreierPicard.up b.O) f * e) ^ N)⁻¹ := by
      rw [hPN, map_div₀, map_div₀, map_pow, mul_pow]
      field_simp
      ring
    rw [eq, map_mul, map_inv₀, val1 hzN, inv_one, mul_one]
    exact small_of_norm hW.1 hν2
  · obtain ⟨y, hy⟩ : ∃ y, y = (f - algebraMap Ω F c) / algebraMap Ω F r := ⟨_, rfl⟩
    rw [← hy] at hV
    have hR : algebraMap Ω F r ≠ 0 := (_root_.map_ne_zero _).2 hr0
    have hf : f = algebraMap Ω F c + algebraMap Ω F r * y := by rw [hy]; field_simp; ring
    obtain ⟨Q, e, hQ, hQd, he, hp⟩ := prod_linear_factors_eq_disc_form hV c r hr0 s
    have hz : LiesOverGaussPoint₂ b (Q.eval₂ (ArtinSchreierPicard.up b.O) y * e) V := Gs_mul_of_valuation_sub_one_lt (liesOverGaussPoint_eval_monic hV Q hQ (hQd hcs)) he
    have hzN := liesOverGaussPoint_pow hz hN
    have hzNi := liesOverGaussPoint_inv₃ hzN
    have hz0 : (Q.eval₂ (ArtinSchreierPicard.up b.O) y * e) ^ N ≠ 0 := by
      intro h0; have := val1 hzN; rw [h0, map_zero] at this; exact zero_ne_one this
    have hPN : Pf = algebraMap Ω F γV * (Q.eval₂ (ArtinSchreierPicard.up b.O) y * e) := by
      show Pf = _
      rw [hPfe]
      have : (s.map fun a => f - algebraMap Ω F a) =
          (s.map fun a => algebraMap Ω F c + algebraMap Ω F r * y - algebraMap Ω F a) := by
        rw [hf]
      rw [this, hp]; ring
    have hν : ‖b.j (μ2 / γV ^ N)‖ = 1 := by
      rw [map_div₀, norm_div, map_pow, norm_pow, hn2, div_self (pow_ne_zero _ hnV0)]
    have hν1 : ‖b.j (γV ^ N / μ1)‖ < 1 := by
      rw [map_div₀, norm_div, map_pow, norm_pow, hn1]
      exact (div_lt_one (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnW0)) N)).2 hlt'
    have h2 := gaussValuation_unit_mul hzNi (div_ne_zero hμ20 (pow_ne_zero _ hγV0)) (norm_le_one_iff.1 hν.le)
      (norm_le_one_iff.1 (by rw [map_inv₀, norm_inv, hν, inv_one]))
    have hAV : algebraMap Ω F γV ≠ 0 := (_root_.map_ne_zero _).2 hγV0
    refine pert h2 ?_
    have eq : Pf ^ N * (algebraMap Ω F μ1)⁻¹ + algebraMap Ω F μ2 * (Pf ^ N)⁻¹ -
        algebraMap Ω F (μ2 / γV ^ N) * ((Q.eval₂ (ArtinSchreierPicard.up b.O) y * e) ^ N)⁻¹ =
        algebraMap Ω F (γV ^ N / μ1) * (Q.eval₂ (ArtinSchreierPicard.up b.O) y * e) ^ N := by
      rw [hPN, map_div₀, map_div₀, map_pow, mul_pow]
      field_simp
      ring
    rw [eq, map_mul, val1 hzN, mul_one]
    exact small_of_norm hV.1 hν1

end GaussValuationMembership
end PadicSections.G.LocalCurveModels
