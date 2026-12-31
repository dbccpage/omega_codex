import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.CongruentToOne
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.GaloisInvariance
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
theorem clearPolesInDiscs_isAwayFromConstantTerms (h0 : L0) (h1 : M1) (h2 : M2) : ClearPolesInDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X a hA ha1
  have hNa : M.IsIntegralOnAllComponents a := ClearPolesInDiscs.mem_gaussValuations_of_norm_coeff_le_one X ha1
  have ht0 : M.t ≠ 0 := fun h => M.ff.2.1 (h ▸ isAlgebraic_zero)
  have hc : ∀ P : HPlace Ω F, ∃ c : Ω, ‖b.j c‖ < 1 ∧
      (a ∉ P.1 → M.t ∈ P.1 → P.1.valuation (1 - algebraMap Ω F c * M.t) < 1) := by
    intro P
    by_cases hP : a ∉ P.1 ∧ M.t ∈ P.1
    · obtain ⟨j, hj⟩ := hA P hP.1
      have hw : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.1 (X.w j)).2 ⟨j, rfl⟩
      have hch : M.ch (X.w j) = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg hw]
      have huI : M.t⁻¹ ∈ IntegralOverChart b (M.ch (X.w j)) := by rw [hch]; exact IntegralClosureSubalgebra.mem_u _
      obtain ⟨c, hv, -⟩ := hj _ huI
      have hv' : P.1.valuation (M.t⁻¹ - algebraMap Ω F c.1) < 1 := hv
      have htP : P.1.valuation M.t ≤ 1 := (P.1.valuation_le_one_iff _).2 hP.2
      refine ⟨c.1, ?_, fun _ _ => ?_⟩
      · have hle : ‖b.j c.1‖ ≤ 1 := (b.ok.2.2.1 c.1).1 c.2
        refine lt_of_le_of_ne hle fun heq => hP.1 ?_
        have hc0 : c.1 ≠ 0 := by
          intro h; rw [h, map_zero, norm_zero] at heq; exact zero_ne_one heq
        refine (PolarDivisorDegree.A_iff_val h1 h2 X a).1 hA P ⟨c.1⁻¹, (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, heq, inv_one]), ?_⟩
        show P.1.valuation (M.t - algebraMap Ω F c.1⁻¹) < 1
        have e : M.t - algebraMap Ω F c.1⁻¹ = -(algebraMap Ω F c.1⁻¹ * M.t) * (M.t⁻¹ - algebraMap Ω F c.1) := by
          have hc0' : algebraMap Ω F c.1 ≠ 0 := (map_ne_zero _).2 hc0
          rw [map_inv₀]; field_simp; ring
        rw [e, map_mul]
        have h3 : P.1.valuation (-(algebraMap Ω F c.1⁻¹ * M.t)) ≤ 1 :=
          (P.1.valuation_le_one_iff _).2 (neg_mem (mul_mem (P.2.1 _) hP.2))
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h3) hv'
      · have e : 1 - algebraMap Ω F c.1 * M.t = M.t * (M.t⁻¹ - algebraMap Ω F c.1) := by
          rw [mul_sub, mul_inv_cancel₀ ht0, mul_comm]
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' htP) hv'
    · refine ⟨0, by rw [map_zero, norm_zero]; exact one_pos, fun h1' h2' => absurd ⟨h1', h2'⟩ hP⟩
  choose c hc using hc
  by_cases ha0 : a = 0
  · refine ⟨a, ?_, hNa, fun j n => by rw [sub_self, norm_zero]; exact one_pos⟩
    rw [ha0]; exact isIntegral_zero
  obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω F M.ff.1 a ha0
  have hT : {P : HPlace Ω F | a ∉ P.1}.Finite := APEv.pole_fin M.ff.1 a
  let N : ℕ := ∑ P ∈ hT.toFinset, (E P).natAbs
  have hcO : ∀ P, c P ∈ b.O := fun P => IntegralClosureFiniteness.mem_O_of_norm (hc P).1.le
  have hfV : ∀ i P, (1 - algebraMap Ω F (c P) * M.t) ∈ M.V i := fun i P =>
    sub_mem (one_mem _) (mul_mem (((Gs_t_V M i).1 (c P)).2 (hcO P)) (ClearPolesInDiscs.t_mem i))
  have hfP : ∀ (P Q : HPlace Ω F), M.t ∈ P.1 → (1 - algebraMap Ω F (c Q) * M.t) ∈ P.1 := fun P Q htP =>
    sub_mem (one_mem _) (mul_mem (P.2.1 _) htP)
  refine ⟨(∏ P ∈ hT.toFinset, (1 - algebraMap Ω F (c P) * M.t) ^ N) * a, ?_, ?_, fun j n => ?_⟩
  · refine ((h1 l Ω κ F b M M.t (Or.inl rfl)).1 _).2 ⟨fun i => mul_mem (prod_mem fun P _ => pow_mem (hfV i P) _) (hNa i),
      fun P htP => ?_⟩
    by_cases haP : a ∈ P.1
    · exact mul_mem (prod_mem fun Q _ => pow_mem (hfP P Q htP) _) haP
    · have hPT : P ∈ hT.toFinset := hT.mem_toFinset.2 haP
      rw [← Finset.mul_prod_erase _ _ hPT]
      apply (P.1.valuation_le_one_iff _).1
      rw [map_mul, map_mul, mul_right_comm]
      have hrest : P.1.valuation (∏ Q ∈ hT.toFinset.erase P, (1 - algebraMap Ω F (c Q) * M.t) ^ N) ≤ 1 :=
        (P.1.valuation_le_one_iff _).2 (prod_mem fun Q _ => pow_mem (hfP P Q htP) _)
      obtain ⟨s, hs⟩ := PadicSections.V.Sec4RUnifB_unif.{0} Ω F M.ff.1 P
      have hva := hE P s hs
      have hxs : P.1.valuation (1 - algebraMap Ω F (c P) * M.t) ≤ P.1.valuation s := hs.2 _ ((hc P).2 haP htP)
      have hN : (E P).natAbs ≤ N := Finset.single_le_sum (f := fun P => (E P).natAbs) (fun _ _ => Nat.zero_le _) hPT
      have hmain : P.1.valuation ((1 - algebraMap Ω F (c P) * M.t) ^ N) * P.1.valuation a ≤ 1 := by
        rw [map_pow, hva]
        calc P.1.valuation (1 - algebraMap Ω F (c P) * M.t) ^ N * P.1.valuation s ^ E P
            ≤ P.1.valuation s ^ N * P.1.valuation s ^ E P := by
              gcongr
          _ = P.1.valuation s ^ ((N : ℤ) + E P) := by
              rw [← zpow_natCast, ← zpow_add₀ (valuation_ne_zero_of_isUnif₄ hs)]
          _ ≤ 1 := by
              rw [← zpow_zero (P.1.valuation s), valuation_zpow_le_zpow_iff_of_isUnif₂ hs]
              omega
      exact mul_le_one' hmain hrest
  · exact fun i => mul_mem (prod_mem fun P _ => pow_mem (hfV i P) _) (hNa i)
  · exact ClearPolesInDiscs.close h0 X j (ClearPolesInDiscs.prod_nr h0 X j _ _ fun P _ =>
      ClearPolesInDiscs.pow_nr h0 X j (ClearPolesInDiscs.lin_nr h0 X j (c P) (hc P).1) N) (ha1 j) n
end PadicSections.G.LocalCurveModels
