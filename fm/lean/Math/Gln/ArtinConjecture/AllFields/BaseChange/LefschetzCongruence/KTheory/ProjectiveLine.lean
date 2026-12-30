import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Function Set Topology ComplexConjugate
open scoped unitInterval

theorem exists_collapse {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space X] [CompactSpace Y]
    {i : Z → X} {j : Z → Y} (hi : IsOpenEmbedding i) (hj : IsInducing j) (o : Y) (h : ∀ y ≠ o, y ∈ range j) :
    ∃ q : C(X, Y), (∀ z, q (i z) = j z) ∧ ∀ x ∉ range i, q x = o := by
  obtain ⟨q, h1, h2⟩ : ∃ q : X → Y, (∀ z, q (i z) = j z) ∧ ∀ x ∉ range i, q x = o :=
    ⟨extend i j fun _ => o, fun z => hi.injective.extend_apply _ _ z, fun x hx => extend_apply' _ _ _ hx⟩
  have key (V : Set Y) (hV : o ∉ V) : q ⁻¹' V = i '' (j ⁻¹' V) := by
    refine Set.ext fun x => ⟨fun hx => ?_, by rintro ⟨z, hz, rfl⟩; simpa [h1] using hz⟩
    obtain ⟨z, rfl⟩ : x ∈ range i := by_contra fun k => hV (h2 x k ▸ hx)
    exact ⟨z, by simpa [h1] using hx, rfl⟩
  refine ⟨⟨q, continuous_def.2 fun V hV => ?_⟩, h1, h2⟩
  by_cases k : o ∈ V
  · rw [← isClosed_compl_iff, ← preimage_compl, key _ (by simpa)]
    exact ((hj.isCompact_preimage' hV.isClosed_compl.isCompact fun y hy => h y (by rintro rfl; exact hy k)).image hi.continuous).isClosed
  · rw [key V k]; exact hi.isOpenMap _ (hV.preimage hj.continuous)

theorem den_ne (z : ℂ) : 1 + z * conj z ≠ 0 := by
  rw [Complex.mul_conj]; norm_cast; linarith [Complex.normSq_nonneg z]

def chart (z : ℂ) : ComplexProjectiveSpace (Fin 2) := ⟨(1 + z * conj z)⁻¹ • !![1, conj z; z, z * conj z], by
  have := den_ne z
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  · simp; field_simp⟩

def pole : ComplexProjectiveSpace (Fin 2) := ⟨!![0, 0; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
  by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp⟩

theorem line_facts (e : ComplexProjectiveSpace (Fin 2)) : ∃ (a : ℝ) (b : ℂ), e.1 = !![(a : ℂ), conj b; b, 1 - a] ∧ a * a + b * conj b = a := by
  obtain ⟨e, h1, h2, h3⟩ := e
  have k i j : conj (e j i) = e i j := congrFun₂ h2 i j
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.1 (k 0 0)
  rw [Matrix.trace_fin_two] at h3
  refine ⟨a, e 1 0, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [← ha, k, ← h3]
  · simpa [Matrix.mul_apply, ← ha, k, mul_comm] using congrFun₂ h1 0 0

theorem chart_surj (e : ComplexProjectiveSpace (Fin 2)) (he : e ≠ pole) : e ∈ range chart := by
  obtain ⟨a, b, h, k⟩ := line_facts e
  have ha : (a : ℂ) ≠ 0 := fun ha => by
    obtain rfl : b = 0 := by simpa [ha] using k
    exact he (Subtype.ext (by simp [h, pole, ha]))
  have : (1 + b / a * conj (b / a))⁻¹ = a := by
    rw [inv_eq_iff_eq_inv]; simp; field_simp; linear_combination k
  refine ⟨b / a, Subtype.ext ?_⟩
  simp only [chart, this, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  linear_combination k

theorem compact_line : CompactSpace (ComplexProjectiveSpace (Fin 2)) := by
  refine isCompact_iff_compactSpace.1 (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : ℂ) 1)).image
    (f := fun z => !![(z.1 : ℂ), conj z.2; z.2, 1 - z.1]) (continuous_matrix fun i j => ?_) |>.of_isClosed_subset
    ((isClosed_eq (by fun_prop) (by fun_prop)).and ((isClosed_eq (by fun_prop) (by fun_prop)).and
      (isClosed_eq (by fun_prop) (by fun_prop)))) fun e he => ?_)
  · fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  obtain ⟨a, b, h, k⟩ := line_facts ⟨e, he⟩
  rw [Complex.mul_conj'] at k
  norm_cast at k
  have h0 : 0 ≤ a := by nlinarith
  have h1 : a ≤ 1 := by nlinarith
  exact ⟨(a, b), ⟨⟨h0, h1⟩, by simp; nlinarith⟩, h.symm⟩

theorem chart_embedding : IsEmbedding chart := by
  have hc : Continuous chart := (Continuous.smul (Continuous.inv₀ (by fun_prop) den_ne)
    (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)).subtype_mk _
  have he i j : Continuous fun e : {e : ComplexProjectiveSpace (Fin 2) // e.1 0 0 ≠ 0} => e.1.1 i j := continuous_subtype_val.subtype_val.matrix_elem i j
  have h0 z : (chart z).1 0 0 ≠ 0 := by simpa [chart] using den_ne z
  refine IsEmbedding.subtypeVal.comp (LeftInverse.isEmbedding (fun z => ?_) ((he 1 0).div (he 0 0) (·.2)) (hc.subtype_mk h0))
  have := den_ne z
  simp [chart]; field_simp

theorem exists_square : ∃ q : C(I × I, ComplexProjectiveSpace (Fin 2)), (∀ s t, q (s, t) = pole ↔ (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1)) ∧
    (∀ x y, q x ≠ pole → q x = q y → x = y) ∧ ∀ e ≠ pole, ∃ x, q x = e := by
  have hs : IsOpenEmbedding unitInterval.sigmoid := ⟨isEmbedding_sigmoid, unitInterval.range_sigmoid ▸ isOpen_Ioo⟩
  obtain ⟨i, hi, hr⟩ : ∃ i : ℂ → I × I, IsOpenEmbedding i ∧ range i = Ioo 0 1 ×ˢ Ioo 0 1 :=
    ⟨_, (hs.prodMap hs).comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding, by
      rw [(Homeomorph.surjective _).range_comp, range_prodMap, unitInterval.range_sigmoid]⟩
  have := compact_line
  obtain ⟨q, h1, h2⟩ := exists_collapse hi chart_embedding.isInducing pole chart_surj
  have h3 x : q x = pole ↔ x ∉ range i := by
    refine ⟨?_, h2 x⟩
    rintro h ⟨z, rfl⟩
    exact den_ne z (by simpa [h1, chart, pole] using congrArg (·.1 0 0) h)
  refine ⟨q, fun s t => ?_, fun x y h e => ?_, fun e he => ?_⟩
  · simp only [h3, hr, mem_prod, mem_Ioo, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]; tauto
  · obtain ⟨x, rfl⟩ := (h3 x).not_left.1 h
    obtain ⟨y, rfl⟩ := (h3 y).not_left.1 (e ▸ h)
    rw [h1, h1] at e
    rw [chart_embedding.injective e]
  · obtain ⟨z, rfl⟩ := chart_surj e he
    exact ⟨_, h1 z⟩

end ArtinAllFields.ComplexKTheory.KTheoryExactness
