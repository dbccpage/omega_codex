import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.RiemannRochUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Conditional
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
theorem mem_of_val' {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L} {f : L} {c : κ} (h : Val W f c) : f ∈ W.1 := by
  have h1 : f - algebraMap κ L c ∈ W.1 := (W.1.valuation_le_one_iff _).1 h.le
  simpa using add_mem h1 (W.2.1 c)
theorem aeval_mem_place₁₁ {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L} {x : L} (hx : x ∈ W.1) (p : Polynomial κ) :
    aeval x p ∈ W.1 := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun n _ => by rw [Algebra.smul_def]; exact mul_mem (W.2.1 _) (pow_mem hx n)
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem reduction_parameter_ne_algebraMap (i : Fin M.n) (c : κ) : M.red i M.t ≠ algebraMap κ (M.Fb i) c := by
  intro h
  have := aeval_red_ne_zero M (Or.inl rfl) i (X_sub_C_ne_zero c)
  rw [map_sub, aeval_X, aeval_C, h, sub_self] at this; exact this rfl
theorem single_reg (i : Fin M.n) {f : M.Fb i} (hf : ∀ Q : HPlace κ (M.Fb i), M.red i M.t ∈ Q.1 → f ∈ Q.1) :
    ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∈ w.2.1 → (Pi.single i f : ∀ j, M.Fb j) w.1 ∈ w.2.1 := by
  rintro ⟨j, Q⟩ hQ
  by_cases hj : j = i
  · subst hj; rw [Pi.single_eq_same]; exact hf Q hQ
  · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
theorem exists_section_separating_places {w w' : M.SpecialFibrePlace} (hw : M.red w.1 M.t ∈ w.2.1) (hw' : M.red w'.1 M.t ∈ w'.2.1) (hne : w' ≠ w) :
    ∃ g : ∀ j, M.Fb j, (∀ w'' : M.SpecialFibrePlace, M.red w''.1 M.t ∈ w''.2.1 → g w''.1 ∈ w''.2.1) ∧
      w.2.1.valuation (g w.1) = 1 ∧ w'.2.1.valuation (g w'.1) < 1 := by
  have := residueField_isAlgClosed_of_constants b
  obtain ⟨i, W⟩ := w
  obtain ⟨i', W'⟩ := w'
  by_cases hii : i' = i
  · subst hii
    have hWW : W' ≠ W := fun h => hne (h ▸ rfl)
    obtain ⟨P0, hP0⟩ := pole_ex (M.rd i').1 (reduction_parameter_ne_algebraMap M i')
    obtain ⟨f, hf, hv, hv'⟩ := riemannRoch_exists_unit_with_zero (M.rd i').1 (P0 := P0) (V := W) (W' := W')
      (fun h => hP0 (h ▸ hw)) (fun h => hWW h.symm) (fun h => hP0 (h ▸ hw'))
    refine ⟨Pi.single i' f, single_reg M i' fun Q hQ => hf Q fun h => hP0 (h ▸ hQ), ?_, ?_⟩
    · simp only [Pi.single_eq_same]; exact hv
    · simp only [Pi.single_eq_same]; exact hv'
  · refine ⟨Pi.single i 1, single_reg M i fun Q _ => one_mem _, ?_, ?_⟩
    · simp only [Pi.single_eq_same, map_one]
    · simp only [Pi.single_eq_of_ne hii, map_zero]; exact zero_lt_one
end M
end ZeroSetFiniteness
theorem finitelyManyBadPlaces_of_conductor (hCd : ConductorPolynomialExists) : FinitelyManyBadPlaces := by
  intro l _ Ω κ F _ _ _ _ b M
  have := ZeroSetFiniteness.residueField_isAlgClosed_of_constants b
  obtain ⟨δ, hδ, hCδ⟩ := hCd l Ω κ F b M M.t (Or.inl rfl)
  have hZ := ZeroSetFiniteness.finite_setOf_valuation_aeval_red_ne_one M (Or.inl rfl) δ hδ
  have hT : {w : M.SpecialFibrePlace | w.2.1.valuation (M.red w.1 M.t) ≠ 1}.Finite := by
    have hsub : {w : M.SpecialFibrePlace | w.2.1.valuation (M.red w.1 M.t) ≠ 1} ⊆
        ⋃ i, Sigma.mk i '' {W : HPlace κ (M.Fb i) | W.1.valuation (M.red i M.t) ≠ 1} := by
      rintro ⟨i, W⟩ h; exact Set.mem_iUnion.2 ⟨i, W, h, rfl⟩
    refine (Set.finite_iUnion fun i => (ZeroSetFiniteness.finite_valuation_ne_one₂ (M.rd i).1 ?_).image _).subset hsub
    intro h0
    have := ZeroSetFiniteness.red_tt M i
    rw [h0, zero_mul] at this; exact zero_ne_one this
  refine (hZ.union hT).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hwt : M.red w.1 M.t ∈ w.2.1 := (w.2.1.valuation_le_one_iff _).1 h2.le
  have hδw := h1 hwt
  apply hw
  refine ⟨fun w' hS => ?_, ?_⟩
  · by_contra hne
    unfold GaussModel.SameChartValues at hS
    rw [ZeroSetFiniteness.ch_eq_t_of_red_mem M hwt] at hS
    have hw't : M.red w'.1 M.t ∈ w'.2.1 := by
      obtain ⟨c1, -, hc1⟩ := hS M.t (IntegralClosureSubalgebra.mem_u _)
      exact ZeroSetFiniteness.mem_of_val' hc1
    obtain ⟨g, hgr, hgw, hgw'⟩ := ZeroSetFiniteness.exists_section_separating_places M hwt hw't hne
    obtain ⟨a, ha, hra⟩ := hCδ g hgr
    obtain ⟨c, hcw, hcw'⟩ := hS a ha
    rw [hra] at hcw hcw'
    have hu1 : w.2.1.valuation (aeval (M.red w.1 M.t) δ * g w.1) = 1 := by rw [map_mul, hδw, hgw, mul_one]
    have hz : Val w'.2 (aeval (M.red w'.1 M.t) δ * g w'.1) 0 := by
      rw [mul_comm]; exact ZeroSetFiniteness.val_mul_zero (ZeroSetFiniteness.val_zero_of_lt hgw') (ZeroSetFiniteness.aeval_mem_place₁₁ hw't δ)
    have hc0' : c = 0 := ZeroSetFiniteness.val_uniq hcw' hz
    subst hc0'
    unfold Val PadicSections.V.IsValueAtPlace at hcw
    rw [map_zero, sub_zero, hu1] at hcw; exact lt_irrefl _ hcw
  · obtain ⟨i, W⟩ := w
    obtain ⟨P0, hP0⟩ := ZeroSetFiniteness.pole_ex (M.rd i).1 (ZeroSetFiniteness.reduction_parameter_ne_algebraMap M i)
    obtain ⟨f, hf, hfu⟩ := ZeroSetFiniteness.exists_uniformizer_regular_off_place (M.rd i).1 (P0 := P0) (V := W) (fun h => hP0 (h ▸ hwt))
    obtain ⟨a, ha, hra⟩ := hCδ (Pi.single i f) (ZeroSetFiniteness.single_reg M i fun Q hQ => hf Q fun h => hP0 (h ▸ hQ))
    rw [ZeroSetFiniteness.ch_eq_t_of_red_mem M hwt]
    refine ⟨a, ha, ?_⟩
    rw [hra, Pi.single_eq_same, mul_comm]
    exact ZeroSetFiniteness.unif_mul hfu hδw
end PadicSections.G.LocalCurveModels
