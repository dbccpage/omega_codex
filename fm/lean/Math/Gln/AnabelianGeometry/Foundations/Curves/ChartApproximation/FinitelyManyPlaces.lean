import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartApproximation.Multiplier
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ChartGluingRegularity
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem samePoint_self (hM1 : M1) (w : M.SpecialFibrePlace) : M.SameChartValues w w := by
  intro a ha
  have := residueField_isAlgClosed_of_constants b
  obtain ⟨c, hc⟩ := val_ex (M.rd w.1).1 w.2 (reg M (ch_eq_t_or_inv M w) (itV M hM1 (ch_eq_t_or_inv M w) ha w.1) ha w.2 (red_chart_regular M w))
  exact ⟨c, hc, hc⟩
theorem eps_cls (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {w0 : M.SpecialFibrePlace} (hw0 : M.red w0.1 u ∈ w0.2.1) (hch : M.ch w0 = u)
    (S : Finset M.SpecialFibrePlace) (hS : ∀ w ∈ S, M.red w.1 u ∈ w.2.1) (K : ℕ) :
    ∃ e : IntegralClosureSubalgebra.I b u, (∀ w, M.SameChartValues w0 w → VanishesToOrder₃ w.2 K (rh M hM1 hu w.1 e - 1)) ∧
      ∀ w ∈ S, ¬ M.SameChartValues w0 w → VanishesToOrder₃ w.2 K (rh M hM1 hu w.1 e) := by
  have := residueField_isAlgClosed_of_constants b
  obtain ⟨y, hy1, hy0⟩ := sep_all M hM1 hu hw0 (S.filter fun w => ¬ M.SameChartValues w0 w) (fun w hw => by
    obtain ⟨hwS, hnS⟩ := Finset.mem_filter.1 hw
    refine ⟨hS w hwS, ?_⟩
    unfold GaussModel.SameChartValues at hnS
    rw [hch] at hnS
    push Not at hnS
    obtain ⟨a, ha, hna⟩ := hnS
    obtain ⟨c, hc⟩ := val_ex (M.rd w0.1).1 w0.2 (reg M hu (itV M hM1 hu ha w0.1) ha w0.2 hw0)
    exact ⟨a, ha, c, hc, hna c hc⟩)
  refine ⟨1 - (1 - y ^ K) ^ K, fun w hSw => ?_, fun w hwS hnS => ?_⟩
  · have hS' := hSw
    unfold GaussModel.SameChartValues at hS'
    rw [hch] at hS'
    have hwu : M.red w.1 u ∈ w.2.1 := by
      obtain ⟨c, -, hc⟩ := hS' u (IntegralClosureSubalgebra.mem_u _)
      exact mem_of_val' hc
    obtain ⟨c, hc0, hcw⟩ := hS' y.1 y.2
    have hc1 : c = 1 := val_uniq hc0 hy1
    have hyw : Val w.2 (rh M hM1 hu w.1 y) 1 := hc1 ▸ hcw
    have hv : Val w.2 (rh M hM1 hu w.1 y ^ K) 1 := val_pow_one hyw (rh_mem_of_red_mem M hM1 hu w hwu y) K
    have hlt : w.2.1.valuation (1 - rh M hM1 hu w.1 y ^ K) < 1 := by
      unfold Val PadicSections.V.IsValueAtPlace at hv; rw [map_one] at hv; rwa [← Valuation.map_neg, neg_sub]
    have e : rh M hM1 hu w.1 (1 - (1 - y ^ K) ^ K) - 1 = -((1 - rh M hM1 hu w.1 y ^ K) ^ K) := by
      rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow]; ring
    rw [e]; exact vanishesToOrder_neg₂ (vanishesToOrder_pow hlt)
  · have hwF : w ∈ S.filter fun w => ¬ M.SameChartValues w0 w := Finset.mem_filter.2 ⟨hwS, hnS⟩
    have hY : w.2.1.valuation (rh M hM1 hu w.1 y) < 1 := by
      have := hy0 w hwF; unfold Val PadicSections.V.IsValueAtPlace at this; simpa using this
    have hYm : rh M hM1 hu w.1 y ∈ w.2.1 := rh_mem_of_red_mem M hM1 hu w (hS w hwS) y
    have e : rh M hM1 hu w.1 (1 - (1 - y ^ K) ^ K) =
        rh M hM1 hu w.1 y ^ K * ∑ j ∈ Finset.range K, (1 - rh M hM1 hu w.1 y ^ K) ^ j := by
      rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow]
      have := geom_sum_mul (1 - rh M hM1 hu w.1 y ^ K) K
      linear_combination this
    rw [e]
    exact vanishesToOrder_mul_right (vanishesToOrder_pow hY) (sum_mem fun j _ => pow_mem (sub_mem (one_mem _) (pow_mem hYm K)) j)
theorem inv_cls (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {w0 : M.SpecialFibrePlace} (hch : M.ch w0 = u)
    (f : IntegralClosureSubalgebra.I b u) {c0 : κ} (hc0 : c0 ≠ 0) (hf : Val w0.2 (rh M hM1 hu w0.1 f) c0) (K : ℕ) :
    ∃ v : IntegralClosureSubalgebra.I b u, ∀ w, M.SameChartValues w0 w → VanishesToOrder₃ w.2 K (rh M hM1 hu w.1 (v * f) - 1) := by
  obtain ⟨d, hd⟩ := b.ok.2.1 c0⁻¹
  set y2 : IntegralClosureSubalgebra.I b u := 1 - cst u d * f
  refine ⟨cst u d * ∑ j ∈ Finset.range K, y2 ^ j, fun w hSw => ?_⟩
  have hS' := hSw
  unfold GaussModel.SameChartValues at hS'
  rw [hch] at hS'
  have hwu : M.red w.1 u ∈ w.2.1 := by
    obtain ⟨c, -, hc⟩ := hS' u (IntegralClosureSubalgebra.mem_u _)
    exact mem_of_val' hc
  obtain ⟨c, hcw0, hcw⟩ := hS' f.1 f.2
  have hcc : c = c0 := val_uniq hcw0 hf
  have hfw : Val w.2 (rh M hM1 hu w.1 f) c0 := hcc ▸ hcw
  have hy2 : Val w.2 (rh M hM1 hu w.1 y2) 0 := by
    have h1 := val_mul (W := w.2) (f := algebraMap κ _ c0⁻¹) (g := rh M hM1 hu w.1 f) (c := c0⁻¹) (d := c0)
      (by unfold Val PadicSections.V.IsValueAtPlace; simp) hfw (rh_mem_of_red_mem M hM1 hu w hwu f)
    rw [inv_mul_cancel₀ hc0] at h1
    have e : rh M hM1 hu w.1 y2 = -(algebraMap κ _ c0⁻¹ * rh M hM1 hu w.1 f - 1) := by
      simp only [y2, map_sub, map_one, map_mul, rh_cst_eq_algebraMap, hd]; ring
    rw [e]
    unfold Val PadicSections.V.IsValueAtPlace at h1 ⊢
    rw [map_one] at h1
    rw [map_zero, sub_zero, Valuation.map_neg]
    exact h1
  have hlt : w.2.1.valuation (rh M hM1 hu w.1 y2) < 1 := by
    unfold Val PadicSections.V.IsValueAtPlace at hy2; simpa using hy2
  have e : rh M hM1 hu w.1 ((cst u d * ∑ j ∈ Finset.range K, y2 ^ j) * f) - 1 = -(rh M hM1 hu w.1 y2 ^ K) := by
    have hg := geom_sum_mul (rh M hM1 hu w.1 y2) K
    have hy2e : rh M hM1 hu w.1 y2 = 1 - rh M hM1 hu w.1 (cst u d) * rh M hM1 hu w.1 f := by
      simp only [y2, map_sub, map_one, map_mul]
    rw [map_mul, map_mul, map_sum]
    simp only [map_pow]
    rw [hy2e] at hg ⊢
    linear_combination -hg
  rw [e]; exact vanishesToOrder_neg₂ (vanishesToOrder_pow hlt)
theorem glue (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (g : ∀ i, M.Fb i) (K : ℕ) :
    ∀ B : Finset M.SpecialFibrePlace, (∀ w ∈ B, M.red w.1 u ∈ w.2.1 ∧ M.ch w = u ∧ g w.1 ∈ w.2.1 ∧
      ∃ f ∈ IntegralOverChart b u, (∃ c ≠ 0, Val w.2 (M.red w.1 f) c) ∧ ∃ a ∈ IntegralOverChart b u, ∀ i, M.red i a = M.red i f * g i) →
    ∃ x : IntegralClosureSubalgebra.I b u, ∀ w ∈ B, VanishesToOrder₃ w.2 K (rh M hM1 hu w.1 x - g w.1) := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _; exact ⟨0, by simp⟩
  | insert w0 B0 hw0 ih =>
    intro hB
    obtain ⟨x0, hx0⟩ := ih fun w hw => hB w (Finset.mem_insert_of_mem hw)
    obtain ⟨hw0u, hch, -, f, hfI, ⟨c0, hc0, hfc⟩, af, hafI, hraf⟩ := hB w0 (Finset.mem_insert_self _ _)
    obtain ⟨v, hv⟩ := inv_cls M hM1 hu hch ⟨f, hfI⟩ hc0 hfc K
    obtain ⟨ε, hε1, hε0⟩ := eps_cls M hM1 hu hw0u hch B0 (fun w hw => (hB w (Finset.mem_insert_of_mem hw)).1) K
    let F' : IntegralClosureSubalgebra.I b u := ⟨f, hfI⟩
    let A : IntegralClosureSubalgebra.I b u := ⟨af, hafI⟩
    refine ⟨x0 + ε * v * (A - F' * x0), fun w hw => ?_⟩
    obtain ⟨hwu, -, hgw, -⟩ := hB w hw
    have hA : rh M hM1 hu w.1 A = rh M hM1 hu w.1 F' * g w.1 := hraf w.1
    have hreg : ∀ z : IntegralClosureSubalgebra.I b u, rh M hM1 hu w.1 z ∈ w.2.1 := fun z => rh_mem_of_red_mem M hM1 hu w hwu z
    by_cases hSw : M.SameChartValues w0 w
    · have e : rh M hM1 hu w.1 (x0 + ε * v * (A - F' * x0)) - g w.1 =
          (rh M hM1 hu w.1 x0 - g w.1) * (-(rh M hM1 hu w.1 ε - 1) + rh M hM1 hu w.1 ε * (-(rh M hM1 hu w.1 (v * F') - 1))) := by
        simp only [map_add, map_mul, map_sub, hA]; ring
      rw [e]
      exact vanishesToOrder_mul_left (sub_mem (hreg x0) hgw) (vanishesToOrder_add₂ (vanishesToOrder_neg₂ (hε1 w hSw)) (vanishesToOrder_mul_left (hreg ε) (vanishesToOrder_neg₂ (hv w hSw))))
    · have hwB0 : w ∈ B0 := by
        rcases Finset.mem_insert.1 hw with rfl | h
        · exact absurd (samePoint_self M hM1 w) hSw
        · exact h
      have e : rh M hM1 hu w.1 (x0 + ε * v * (A - F' * x0)) - g w.1 =
          (rh M hM1 hu w.1 x0 - g w.1) + rh M hM1 hu w.1 ε * (rh M hM1 hu w.1 (v * (A - F' * x0))) := by
        simp only [map_add, map_mul]; ring
      rw [e]
      exact vanishesToOrder_add₂ (hx0 w hwB0) (vanishesToOrder_mul_right (hε0 w hwB0 hSw) (hreg _))
end M
end ChartGluingRegularity
end PadicSections.G.LocalCurveModels
