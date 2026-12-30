import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.SeparableData
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.DeuringReduction
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.PlaceExists
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOnePlace.Table

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V PadicSections.K PadicSections.G.ReductionWithoutDefect

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem finrank_riemannRochSpace_eq (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F)
    (hD : 2 * g - 1 ≤ HDiv.deg D) : (Module.finrank k (LSp D) : ℤ) = HDiv.deg D + 1 - g :=
  finrank_LSp_of_large_degree CBaseT_base riemannRoch_all_function_fields hF hg D hD

omit [IsAlgClosed k] in
theorem riemannRochSpace_mono₆ {D D' : HDiv k F} (h : ∀ V, D V ≤ D' V) : LSp D ≤ LSp D' := by
  intro f hf
  rw [mem_riemannRochSpace_iff_inL₃] at hf ⊢
  intro V t ht
  exact (hf V t ht).trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (unif_ne V ht)) ht.1.le
    (neg_le_neg (h V)))

theorem divisor_apply_le_deg_of_nonneg (hF : IsFunField k F) {D : HDiv k F} (h : ∀ V, 0 ≤ D V) (P : HPlace k F) :
    D P ≤ HDiv.deg D := by
  unfold HDiv.deg Finsupp.sum
  simp only [place_deg_eq_one_of_isAlgClosed₄ hF, Nat.cast_one, mul_one]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun V _ => h V) hP
  · rw [Finsupp.notMem_support_iff.1 hP]; exact Finset.sum_nonneg fun V _ => h V

theorem mem_place_of_mem_riemannRochSpace₂ (hF : IsFunField k F) {D : HDiv k F} {f : F} (hf : f ∈ LSp D) {V : HPlace k F}
    (hV : D V = 0) : f ∈ V.1 := by
  obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).1 V
  have := mem_riemannRochSpace_iff_inL₃.1 hf V t ht
  rw [hV, neg_zero, zpow_zero] at this
  exact (V.1.valuation_le_one_iff _).1 this

theorem exists_single_pole_function (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (P : HPlace k F) (a : ℤ)
    (ha : 2 * g ≤ a) : ∃ (f : F) (Df : HDiv k F), f ≠ 0 ∧ IsDivOf k F f Df ∧ Df P = -a ∧
      f ∈ LSp (Finsupp.single P a) := by
  classical
  have h1 := finrank_riemannRochSpace_eq hF hg (Finsupp.single P a) (by rw [FunctionFieldNonGapPole.deg_single hF]; omega)
  have h2 := finrank_riemannRochSpace_eq hF hg (Finsupp.single P (a - 1)) (by rw [FunctionFieldNonGapPole.deg_single hF]; omega)
  rw [FunctionFieldNonGapPole.deg_single hF] at h1 h2
  have := (hg.1 (Finsupp.single P (a - 1))).1
  have hn : ¬ LSp (Finsupp.single P a) ≤ LSp (Finsupp.single P (a - 1)) := fun h => by
    have := Submodule.finrank_mono h
    omega
  obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hn
  have hf0 : f ≠ 0 := fun h => hf' (h ▸ zero_mem _)
  obtain ⟨Df, hDf⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).2 f hf0
  have hb := neg_le_of_inL_of_isDivOf (exists_isUnif_and_exists_isDivOf₂ hF).1 hDf (mem_riemannRochSpace_iff_inL₃.1 hf)
  refine ⟨f, Df, hf0, hDf, ?_, hf⟩
  by_contra hne
  refine hf' (mem_riemannRochSpace_iff_inL₃.2 (inL_of_isDivOf₂ hDf fun V => ?_))
  have := hb V
  simp only [Finsupp.single_apply] at this ⊢
  split_ifs at this ⊢ with h
  · subst h; omega
  · exact this

theorem exists_sub_smul_mem_riemannRochSpace (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F)
    (hD : 2 * g - 1 ≤ HDiv.deg D) (P : HPlace k F) {y f : F} (hy : y ∈ LSp (D + Finsupp.single P 1))
    (hy' : y ∉ LSp D) (hf : f ∈ LSp (D + Finsupp.single P 1)) : ∃ c : k, f - c • y ∈ LSp D := by
  classical
  have e : HDiv.deg (D + Finsupp.single P 1) = HDiv.deg D + 1 := by
    rw [CPMove_deg_add, FunctionFieldNonGapPole.deg_single hF]
  have h1 := finrank_riemannRochSpace_eq hF hg D hD
  have h2 := finrank_riemannRochSpace_eq hF hg (D + Finsupp.single P 1) (by omega)
  have := (hg.1 (D + Finsupp.single P 1)).1
  have hle : LSp D ⊔ Submodule.span k {y} ≤ LSp (D + Finsupp.single P 1) :=
    sup_le (riemannRochSpace_mono₆ fun V => by
      simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hy)
  have := Submodule.finiteDimensional_of_le hle
  have hlt : LSp D < LSp D ⊔ Submodule.span k {y} := lt_of_le_of_ne le_sup_left fun h =>
    hy' (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [← Submodule.eq_of_le_of_finrank_le hle (by omega)] at hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  exact ⟨c, by simpa using ha⟩

theorem nonempty_degreeOnePlaceMulTable (hF : IsFunField k F) (T : Finset F) (hT : (0 : F) ∉ T) :
    Nonempty (DegreeOnePlaceMulTable k F T) := by
  classical
  obtain ⟨⟨g, hg⟩, -⟩ := CBaseT_base k F hF
  obtain ⟨x0, hx0, -⟩ := hF.2.1
  obtain ⟨P⟩ := PadicSections.G.PlaceOfTranscendental.nonempty_place_of_transcendental hx0
  have hP1 := place_deg_eq_one_of_isAlgClosed₄ hF P
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℕ, 2 * g ≤ m ∧ ((m + 1 : ℕ) : k) ≠ 0 := by
    by_cases h : ((2 * g + 1 : ℕ) : k) = 0
    · exact ⟨2 * g + 1, by omega, by rw [Nat.cast_succ, h]; simp⟩
    · exact ⟨2 * g, le_rfl, h⟩
  obtain ⟨t, ht, hdisc⟩ := RationalPlaceTable.exists_uniformizer_of_deg_one hF P hP1
  obtain ⟨x, Dx, -, hDx, hxP, hxL⟩ := exists_single_pole_function hF hg P ((m + 1 : ℕ) : ℤ) (by omega)
  have hxA : x ∈ RegularAwayFromPlace P := fun V hV => mem_place_of_mem_riemannRochSpace₂ hF hxL (Finsupp.single_eq_of_ne hV)
  have hxT : Transcendental k x := by
    intro halg
    obtain ⟨c, rfl⟩ := hF.2.2 _ halg
    have := nonneg_of_isDivOf_of_mem hDx ht (P.2.1 c)
    omega
  let C : SinglePoleData k F :=
    { P := P
      t := t
      x := x
      m := m
      t0 := B.Voc_unif_ne_zero P ht
      t1 := ht.1
      disc := hdisc
      res := fun z hz => PadicSections.K.exists_const_congr_of_mem_place P hP1 hz
      const := regularEverywhereConstant_holds.{0} k F hF
      xA := hxA
      vx := by rw [hDx P t ht, hxP]
      frac := exists_mul_mem_regularAwayFromPlace P hxA (algebraicOverTranscendental_holds.{0} k F hF x hxT) }
  have : Algebra.IsSeparable (IntermediateField.adjoin k {C.tab.x}) F := by
    by_contra h
    have h0 := Algebra.trace_eq_zero_of_not_isSeparable h
    have h1 := Algebra.trace_algebraMap_of_basis (TableRatFuncBasis C.tab) 1
    rw [h0, Fintype.card_fin, nsmul_one, LinearMap.zero_apply] at h1
    apply hm0
    apply (algebraMap k (IntermediateField.adjoin k {C.tab.x})).injective
    rw [map_natCast, map_zero]
    exact h1.symm
  obtain ⟨D, -⟩ := exists_degreeOnePlaceMulTable C.tab T hT
  exact ⟨D⟩

end PadicSections.G.FunctionFieldLanglands
