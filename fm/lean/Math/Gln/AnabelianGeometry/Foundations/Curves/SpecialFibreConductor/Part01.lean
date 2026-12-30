import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Uniformizers
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
theorem vunit {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L} {x y : L} (hxy : x * y = 1)
    (hx : x ∈ W.1) (hy : y ∈ W.1) : W.1.valuation x = 1 := by
  refine le_antisymm (vle hx) ?_
  calc (1 : _) = W.1.valuation x * W.1.valuation y := by rw [← map_mul, hxy, map_one]
    _ ≤ W.1.valuation x * 1 := mul_le_mul' (le_refl _) (vle hy)
    _ = _ := mul_one _
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem ch_eq_t_of_red_mem {w : M.SpecialFibrePlace} (h : M.red w.1 M.t ∈ w.2.1) : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos h]
theorem chart_eq_inv_of_red_not_mem {w : M.SpecialFibrePlace} (h : M.red w.1 M.t ∉ w.2.1) : M.ch w = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg h]
theorem red_tt (i : Fin M.n) : M.red i M.t * M.red i M.t⁻¹ = 1 := by
  rw [← IntegralClosureSubalgebra.red_mul (IntegralClosureSubalgebra.t_mem i) (IntegralClosureSubalgebra.u_mem i), mul_inv_cancel₀ (IntegralClosureSubalgebra.t_ne M), IntegralClosureSubalgebra.red_one]
theorem red_t_inv (i : Fin M.n) : M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := eq_inv_of_mul_eq_one_right (red_tt M i)
theorem separated_and_exists_uniformizer_chart (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {w : M.SpecialFibrePlace} (hch : M.ch w = u)
    (hwu : M.red w.1 u ∈ w.2.1) (hGd : M.Gd w) :
    (∀ w' : M.SpecialFibrePlace, M.red w'.1 u ∈ w'.2.1 → w' ≠ w → ∃ a ∈ IntegralOverChart b u, ∃ c, Val w.2 (M.red w.1 a) c ∧ ¬ Val w'.2 (M.red w'.1 a) c) ∧
    ∃ a ∈ IntegralOverChart b u, IsUnif w.2 (M.red w.1 a) := by
  obtain ⟨h1, h2⟩ := hGd
  rw [hch] at h2
  refine ⟨fun w' _ hne => ?_, h2⟩
  have hnS : ¬ M.SameChartValues w w' := fun h => hne (h1 w' h)
  unfold GaussModel.SameChartValues at hnS
  rw [hch] at hnS
  push Not at hnS
  obtain ⟨a, ha, hna⟩ := hnS
  have := residueField_isAlgClosed_of_constants b
  obtain ⟨c, hc⟩ := val_ex (M.rd w.1).1 w.2 (reg M hu (itV M hM1 hu ha w.1) ha w.2 hwu)
  exact ⟨a, ha, c, hc, hna c hc⟩
theorem shift (hM1 : M1) {a : F} (ha : a ∈ IntegralOverChart b M.t) : ∃ D : ℕ, a * M.t⁻¹ ^ D ∈ IntegralOverChart b M.t⁻¹ := by
  have hΩ := LtL_algClosed b
  have hFF : IsFunField Ω F := M.ff.1
  have ht0 : M.t ≠ 0 := IntegralClosureSubalgebra.t_ne M
  by_cases ha0 : a = 0
  · exact ⟨0, by rw [ha0, zero_mul]; exact (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.zero_mem _)⟩
  have hZ := finite_valuation_ne_one₂ hFF ht0
  have hm : ∀ P ∈ hZ.toFinset, ∃ m : ℕ, ∀ s, IsUnif P s → P.1.valuation s ^ m ≤ P.1.valuation a⁻¹ :=
    fun P _ => ord_bd hFF P (inv_ne_zero ha0)
  choose! mP hmP using hm
  refine ⟨hZ.toFinset.sup mP, ?_⟩
  rw [(hM1 l Ω κ F b M M.t⁻¹ (Or.inr rfl)).1]
  refine ⟨fun i => mul_mem (itV M hM1 (Or.inl rfl) ha i) (pow_mem (IntegralClosureSubalgebra.u_mem i) _), fun P hP => ?_⟩
  by_cases htP : M.t ∈ P.1
  · have haP := (((hM1 l Ω κ F b M M.t (Or.inl rfl)).1 a).1 ha).2 P htP
    exact mul_mem haP (pow_mem hP _)
  · have hne : P.1.valuation M.t ≠ 1 := fun h => htP ((P.1.valuation_le_one_iff _).1 h.le)
    have hvt : P.1.valuation M.t⁻¹ < 1 := by
      refine lt_of_le_of_ne (vle hP) fun h => hne ?_
      rw [map_inv₀] at h; exact inv_eq_one.1 h
    have hPs : P ∈ hZ.toFinset := hZ.mem_toFinset.2 hne
    obtain ⟨s, hs⟩ := unif_ex hFF P
    apply (P.1.valuation_le_one_iff _).1
    rw [map_mul, map_pow]
    have h1 : P.1.valuation M.t⁻¹ ^ (hZ.toFinset.sup mP) ≤ P.1.valuation s ^ (mP P) :=
      le_trans (pow_le_pow_of_le_one zero_le hvt.le (Finset.le_sup hPs)) (pow_le_pow_left₀ zero_le (hs.2 _ hvt) _)
    calc P.1.valuation a * P.1.valuation M.t⁻¹ ^ _ ≤ P.1.valuation a * P.1.valuation a⁻¹ :=
          mul_le_mul' (le_refl _) (h1.trans (hmP P hPs s hs))
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
theorem separated_and_exists_uniformizer_inv_chart (hM1 : M1) {w : M.SpecialFibrePlace} (hwt : M.red w.1 M.t ∈ w.2.1) (hwu : M.red w.1 M.t⁻¹ ∈ w.2.1) (hGd : M.Gd w) :
    (∀ w' : M.SpecialFibrePlace, M.red w'.1 M.t⁻¹ ∈ w'.2.1 → w' ≠ w → ∃ a ∈ IntegralOverChart b M.t⁻¹, ∃ c, Val w.2 (M.red w.1 a) c ∧ ¬ Val w'.2 (M.red w'.1 a) c) ∧
    ∃ a ∈ IntegralOverChart b M.t⁻¹, IsUnif w.2 (M.red w.1 a) := by
  have := residueField_isAlgClosed_of_constants b
  obtain ⟨hsep, hun⟩ := separated_and_exists_uniformizer_chart M hM1 (Or.inl rfl) (ch_eq_t_of_red_mem M hwt) hwt hGd
  have hv1 : w.2.1.valuation (M.red w.1 M.t) = 1 := vunit (red_tt M w.1) hwt hwu
  have hv1' : w.2.1.valuation (M.red w.1 M.t⁻¹) = 1 := vunit (by rw [mul_comm]; exact red_tt M w.1) hwu hwt
  obtain ⟨γ, hγ⟩ := val_ex (M.rd w.1).1 w.2 hwt
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    unfold Val PadicSections.V.IsValueAtPlace at hγ; rw [map_zero, sub_zero, hv1] at hγ; exact lt_irrefl _ hγ
  have hγi : Val w.2 (M.red w.1 M.t⁻¹) γ⁻¹ := by
    rw [red_t_inv M w.1]; exact val_inv hγ hγ0 (red_t_inv M w.1 ▸ hwu)
  have hwD : ∀ D : ℕ, ∀ {a : F}, a ∈ IntegralOverChart b M.t → ∀ j, M.red j (a * M.t⁻¹ ^ D) = M.red j a * M.red j M.t⁻¹ ^ D :=
    fun D a ha j => by
      rw [IntegralClosureSubalgebra.red_mul (itV M hM1 (Or.inl rfl) ha j) (pow_mem (IntegralClosureSubalgebra.u_mem j) D), IntegralClosureSubalgebra.red_pow (IntegralClosureSubalgebra.u_mem j) D]
  refine ⟨fun w' hw'u hne => ?_, ?_⟩
  · by_cases hw't : M.red w'.1 M.t ∈ w'.2.1
    · obtain ⟨γ', hγ'⟩ := val_ex (M.rd w'.1).1 w'.2 hw't
      have hv1w : w'.2.1.valuation (M.red w'.1 M.t) = 1 := vunit (red_tt M w'.1) hw't hw'u
      have hγ'0 : γ' ≠ 0 := by
        rintro rfl
        unfold Val PadicSections.V.IsValueAtPlace at hγ'; rw [map_zero, sub_zero, hv1w] at hγ'; exact lt_irrefl _ hγ'
      have hγ'i : Val w'.2 (M.red w'.1 M.t⁻¹) γ'⁻¹ := by
        rw [red_t_inv M w'.1]; exact val_inv hγ' hγ'0 (red_t_inv M w'.1 ▸ hw'u)
      by_cases hγγ : γ = γ'
      · obtain ⟨a, ha, c, hc, hnc⟩ := hsep w' hw't hne
        obtain ⟨D, hD⟩ := shift M hM1 ha
        refine ⟨a * M.t⁻¹ ^ D, hD, c * γ⁻¹ ^ D, ?_, fun hv => ?_⟩
        · rw [hwD D ha]; exact val_mul hc (val_pow hγi hwu D) (pow_mem hwu D)
        · obtain ⟨c'', hc''⟩ := val_ex (M.rd w'.1).1 w'.2 (reg M (Or.inl rfl) (itV M hM1 (Or.inl rfl) ha w'.1) ha w'.2 hw't)
          have hv2 := val_mul hc'' (val_pow hγ'i hw'u D) (pow_mem hw'u D)
          rw [hwD D ha] at hv
          have e := val_uniq hv hv2
          rw [← hγγ] at e
          have hcc : c = c'' := mul_right_cancel₀ (pow_ne_zero D (inv_ne_zero hγ0)) e
          exact hnc (hcc ▸ hc'')
      · refine ⟨M.t⁻¹, IntegralClosureSubalgebra.mem_u _, γ⁻¹, hγi, fun hv => hγγ (inv_injective (val_uniq hv hγ'i))⟩
    · refine ⟨M.t⁻¹, IntegralClosureSubalgebra.mem_u _, γ⁻¹, hγi, fun hv => ?_⟩
      have hlt : w'.2.1.valuation (M.red w'.1 M.t⁻¹) < 1 := by
        refine lt_of_le_of_ne (vle hw'u) fun h => hw't ?_
        rw [red_t_inv M w'.1, map_inv₀] at h
        exact (w'.2.1.valuation_le_one_iff _).1 (inv_eq_one.1 h).le
      exact inv_ne_zero hγ0 (val_uniq hv (val_zero_of_lt hlt))
  · obtain ⟨π, hπ, hπu⟩ := hun
    obtain ⟨D, hD⟩ := shift M hM1 hπ
    refine ⟨π * M.t⁻¹ ^ D, hD, ?_⟩
    rw [hwD D hπ]
    exact unif_mul hπu (by rw [map_pow, hv1', one_pow])
end M
end ZeroSetFiniteness
theorem goodPlaceSeparatedUniformizer_holds (hM1 : M1) : GoodPlaceSeparatedUniformizer := by
  intro l _ Ω κ F _ _ _ _ b M u hu w hwu hGd
  rcases hu with rfl | rfl
  · exact ZeroSetFiniteness.separated_and_exists_uniformizer_chart M hM1 (Or.inl rfl) (ZeroSetFiniteness.ch_eq_t_of_red_mem M hwu) hwu hGd
  · by_cases hwt : M.red w.1 M.t ∈ w.2.1
    · exact ZeroSetFiniteness.separated_and_exists_uniformizer_inv_chart M hM1 hwt hwu hGd
    · exact ZeroSetFiniteness.separated_and_exists_uniformizer_chart M hM1 (Or.inr rfl) (ZeroSetFiniteness.chart_eq_inv_of_red_not_mem M hwt) hwu hGd
end PadicSections.G.LocalCurveModels
