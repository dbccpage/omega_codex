import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartApproximation.LocalFractions
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ChartGluingRegularity
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem valuation_eq_one_of_Sml_sub_one {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L} {K : ℕ} (hK : 1 ≤ K) {f : L}
    (h : VanishesToOrder₃ W K (f - 1)) (hs : ∃ s, IsUnif W s) : W.1.valuation f = 1 := by
  obtain ⟨s, hs⟩ := hs
  have h1 : W.1.valuation (f - 1) < 1 :=
    lt_of_le_of_lt (h s hs) (lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hs.1.le hK) (by rw [pow_one]; exact hs.1))
  have e : f = (f - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h1), map_one]
theorem red_parameter_ne_zero {t' : F}
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U) (i : Fin M.n) :
    M.red i t' ≠ 0 := by
  have := aeval_red_ne_zero (ChangeChart M t' h) (Or.inl rfl) i (X_ne_zero (R := κ))
  rwa [aeval_X] at this
theorem exists_unit_multiplier_red_eq_mul (hM1 : M1) (hM2 : M2) (hV : ChartChangeTransfer) {t' : F}
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U)
    {m : ℕ} (hm3 : ∀ u, u = M.t ∨ u = M.t⁻¹ → ∀ g : ∀ i, M.Fb i, (∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 → g w.1 ∈ w.2.1 ∧
      (¬ M.Gd w → ∀ s, IsUnif w.2 s → w.2.1.valuation (g w.1) ≤ w.2.1.valuation s ^ m)) → ∃ a ∈ IntegralOverChart b u, ∀ i, M.red i a = g i)
    {g : ∀ i, M.Fb i} (hg : ∀ w : M.SpecialFibrePlace, M.red w.1 t' ∈ w.2.1 → g w.1 ∈ w.2.1 ∧ (¬ M.Gd w → VanishesToOrder₃ w.2 m (g w.1)))
    {w : M.SpecialFibrePlace} (hwt : M.red w.1 t' ∈ w.2.1) :
    ∃ f ∈ IntegralOverChart b t', w.2.1.valuation (M.red w.1 f) = 1 ∧ ∃ a ∈ IntegralOverChart b t', ∀ i, M.red i a = M.red i f * g i := by
  have := residueField_isAlgClosed_of_constants b
  have hu := ch_eq_t_or_inv M w
  have huw := red_chart_regular M w
  have hP : {w' : M.SpecialFibrePlace | M.red w'.1 t' ∉ w'.2.1}.Finite := by
    have hsub : {w' : M.SpecialFibrePlace | M.red w'.1 t' ∉ w'.2.1} ⊆
        ⋃ i, Sigma.mk i '' {W : HPlace κ (M.Fb i) | W.1.valuation (M.red i t') ≠ 1} := by
      rintro ⟨i, W⟩ hW
      exact Set.mem_iUnion.2 ⟨i, W, fun h1 => hW ((W.1.valuation_le_one_iff _).1 h1.le), rfl⟩
    exact (Set.finite_iUnion fun i => (finite_valuation_ne_one₂ (M.rd i).1 (red_parameter_ne_zero M h i)).image _).subset hsub
  have hPS : ({w' : M.SpecialFibrePlace | M.red w'.1 t' ∉ w'.2.1} ∩ {w' : M.SpecialFibrePlace | M.red w'.1 (M.ch w) ∈ w'.2.1}).Finite :=
    hP.subset Set.inter_subset_left
  set S := hPS.toFinset with hSdef
  have hSm : ∀ w'' ∈ S, M.red w''.1 t' ∉ w''.2.1 ∧ M.red w''.1 (M.ch w) ∈ w''.2.1 := fun w'' hw'' =>
    hPS.mem_toFinset.1 hw''
  have hk : ∀ w'' ∈ S, ∃ k : ℕ, ∀ s, IsUnif w''.2 s → w''.2.1.valuation (g w''.1) * w''.2.1.valuation s ^ k ≤ 1 := by
    intro w'' _
    by_cases hg0 : g w''.1 = 0
    · exact ⟨0, fun s _ => by rw [hg0, map_zero, zero_mul]; exact zero_le⟩
    · obtain ⟨k, hk⟩ := ord_bd (M.rd w''.1).1 w''.2 (inv_ne_zero hg0)
      refine ⟨k, fun s hs => ?_⟩
      calc _ ≤ w''.2.1.valuation (g w''.1) * w''.2.1.valuation (g w''.1)⁻¹ := mul_le_mul' (le_refl _) (hk s hs)
        _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
  choose! kf hkf using hk
  set K := m + S.sup kf + 1 with hK
  obtain ⟨ε, hε1, hε0⟩ := eps M hM1 hu huw S (fun w'' hw'' => by
    refine ⟨(hSm w'' hw'').2, ?_⟩
    have hnS : ¬ M.SameChartValues w w'' := fun hS => by
      have hS' := ((hV l Ω κ F b M t' h w).2.1 w'').2 hS
      have hchw : (ChangeChart M t' h).ch w = t' := ch_eq_t_of_red_mem (ChangeChart M t' h) hwt
      unfold GaussModel.SameChartValues at hS'
      rw [hchw] at hS'
      obtain ⟨c, -, hc⟩ := hS' t' (IntegralClosureSubalgebra.mem_u _)
      exact (hSm w'' hw'').1 (mem_of_val' hc)
    unfold GaussModel.SameChartValues at hnS
    push Not at hnS
    obtain ⟨a, ha, hna⟩ := hnS
    obtain ⟨c, hc⟩ := val_ex (M.rd w.1).1 w.2 (reg M hu (itV M hM1 hu ha w.1) ha w.2 huw)
    exact ⟨a, ha, c, hc, hna c hc⟩) K
  obtain ⟨a, ha, hra⟩ := hm3 (M.ch w) hu (fun i => g i * rh M hM1 hu i ε) (by
    intro w' hw'
    by_cases hw'S : w' ∈ S
    · have hsm : VanishesToOrder₃ w'.2 m (g w'.1 * rh M hM1 hu w'.1 ε) := by
        intro s hs
        have h1 := hkf w' hw'S s hs
        have h2 := hε0 w' hw'S s hs
        have hle : w'.2.1.valuation s ^ K ≤ w'.2.1.valuation s ^ kf w' * w'.2.1.valuation s ^ m := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one zero_le hs.1.le (by have := Finset.le_sup (f := kf) hw'S; omega)
        rw [map_mul]
        calc _ ≤ w'.2.1.valuation (g w'.1) * (w'.2.1.valuation s ^ kf w' * w'.2.1.valuation s ^ m) :=
              mul_le_mul' (le_refl _) (h2.trans hle)
          _ = (w'.2.1.valuation (g w'.1) * w'.2.1.valuation s ^ kf w') * w'.2.1.valuation s ^ m := (mul_assoc _ _ _).symm
          _ ≤ 1 * w'.2.1.valuation s ^ m := mul_le_mul' h1 (le_refl _)
          _ = _ := one_mul _
      refine ⟨?_, fun _ => hsm⟩
      obtain ⟨s, hs⟩ := unif_ex (M.rd w'.1).1 w'.2
      exact (w'.2.1.valuation_le_one_iff _).1 ((hsm s hs).trans (pow_le_one₀ zero_le hs.1.le))
    · have hw't : M.red w'.1 t' ∈ w'.2.1 := by
        by_contra hn; exact hw'S (hPS.mem_toFinset.2 ⟨hn, hw'⟩)
      have hεm := rh_mem_of_red_mem M hM1 hu w' hw' ε
      exact ⟨mul_mem (hg w' hw't).1 hεm, fun hb => vanishesToOrder_mul_right ((hg w' hw't).2 hb) hεm⟩)
  obtain ⟨a', ha', s', hs', hs'w, hra'⟩ := lr M hM1 hM2 hV h hwt ha
  obtain ⟨e', he', s'', hs'', hs''w, hre'⟩ := lr M hM1 hM2 hV h hwt ε.2
  have hVt : ∀ {x : F}, x ∈ IntegralOverChart b t' → ∀ i, x ∈ M.V i := fun hx i => itV (ChangeChart M t' h) hM1 (Or.inl rfl) hx i
  have hεw : w.2.1.valuation (rh M hM1 hu w.1 ε) = 1 :=
    valuation_eq_one_of_Sml_sub_one (by omega) hε1 (unif_ex (M.rd w.1).1 w.2)
  refine ⟨s' * e', (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.mul_mem _ hs' he'), ?_, s'' * a', (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.mul_mem _ hs'' ha'), fun i => ?_⟩
  · rw [IntegralClosureSubalgebra.red_mul (hVt hs' w.1) (hVt he' w.1), map_mul, hs'w, hre' w.1, map_mul, hs''w]
    have : M.red w.1 ε.1 = rh M hM1 hu w.1 ε := rfl
    rw [this, hεw]; simp
  · rw [IntegralClosureSubalgebra.red_mul (hVt hs'' i) (hVt ha' i), IntegralClosureSubalgebra.red_mul (hVt hs' i) (hVt he' i), hra' i, hra i, hre' i]
    rw [rh_eq_red]; ring
end M
end ChartGluingRegularity
end PadicSections.G.LocalCurveModels
