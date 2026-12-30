import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Coefficients

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Submodule Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {d : ℕ}

namespace Division

theorem exists_eq_sum_evaluations {M N : Submodule Qbar F} (hN : N ≤ M) (Λ : F →ₗ[Qbar] Qbar) {n : ℕ}
    {z : Fin n → Point F} {γ : Fin n → F} (hγ : ∀ i, (z i).IsGenerator M (γ i))
    (h : ∀ f ∈ N, (∀ i, z i (f / γ i) = 0) → Λ f = 0) :
    ∃ m : Fin n → Qbar, ∀ f ∈ N, Λ f = ∑ i, m i * z i (f / γ i) := by
  let ev : Fin n → N →ₗ[Qbar] Qbar := fun i =>
    { toFun := fun f => z i (f.1 / γ i)
      map_add' := fun f g => by
        rw [coe_add, add_div, (z i).value_add ((hγ i).2.2 _ (hN f.2)) ((hγ i).2.2 _ (hN g.2))]
      map_smul' := fun m f => by simp [smul_div_assoc] }
  obtain ⟨m, hm⟩ := (mem_span_range_iff_exists_fun Qbar).1
    (mem_span_of_iInf_ker_le_ker (L := ev) (K := Λ ∘ₗ N.subtype) fun f hf => h f f.2 ((mem_iInf _).1 hf))
  exact ⟨m, fun f hf => by simpa [ev] using (LinearMap.congr_fun hm ⟨f, hf⟩).symm⟩

theorem IsExpansion.exists_finite {T : Tower p F} {C : Coordinates F d} {e : Set F} {j w : ℕ} {Λ : F →ₗ[Qbar] Qbar}
    {c : F →ₗ[Qbar] Centre T.toPeriodMap →₀ Qbar} (hc : IsExpansion (C.topForms (e * T.t ^ j)) w Λ c)
    (hS : Skoda F) (hx : ∀ i, C.x i ∈ T.X) (he : IsFree T.X T.t e) (hj : d + 2 ≤ j)
    (hker : ∀ a, ∀ f ∈ C.topForms (e * T.t ^ j),
      f / Centre.frame a ^ j ∈ kernelForms T.toPeriodMap C e a.point a.frame → c f a = 0)
    (hboundary : ∀ a, Centre.point a ∉ T.interior → ∀ f ∈ C.topForms (e * T.t ^ j), c f a = 0)
    {Z : IntermediateField Qbar F} (hZ : IsSmoothLevel Z T.t) (hXZ : T.X ≤ Z) :
    ∃ P : Set (Point F × F), P.Finite ∧
      (∀ x ∈ P, x.1 ∈ T.interior ∧ x.1.IsGenerator (C.topForms (e * T.t ^ (j + w))) x.2) ∧
      ∀ f ∈ forms C (Z ⊔ T.tower) (e * T.t ^ (j + w)), (∀ x ∈ P, x.1 (f / x.2) = 0) → Λ f = 0 := by
  classical
  have ht := T.isLinearSystem.mono T.le_tower
  have hxZ := fun i => hXZ (hx i)
  obtain ⟨u, hu⟩ : (forms C Z (e * T.t ^ j)).FG := (fg_iff_finiteDimensional _).2
    (hZ.finiteDimensional_topForms C hxZ ((he.mono hXZ).mul hZ.isLinearSystem
      (hZ.isLinearSystem.isFree.pow hZ.isLinearSystem j)))
  choose! P hP hgen hzero using fun (a : Centre T.toPeriodMap) ha =>
    exists_finite_evaluations (j := j + w) hx he ha a.inChart hZ.fg hXZ (by omega)
  set S := {a | a ∈ u.biUnion (fun f => (c f).support) ∧ a.point ∈ T.interior}
  refine ⟨⋃ a ∈ S, P a, ((Finset.finite_toSet _).sep _).biUnion fun a ha => hP a ha.2, fun x hx => ?_, fun f hf h => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hx
    exact hgen a ha.2 x hxa
  have hf' := forms_mono le_top hf
  obtain ⟨g, hg, hfg, hsum⟩ := hc.exists_eq_sum <| mul_le_mul' (span_le.2 (subset_sections (ht.pow w).subset))
    inf_le_left (((skodaOn_top T hS C).forms_add (he.mono le_top) hj w).le hf')
  refine hsum.exists.elim fun _ hsum => hsum.trans (Finset.sum_eq_zero fun a _ => ?_)
  by_cases ha : a.point ∈ T.interior
  swap
  · exact hboundary a ha _ (hg a)
  by_cases haS : a ∈ S
  · exact hker a _ (hg a) ((sub_mem_iff_right _ (hzero a ha f hf fun x hx => h x (Set.mem_biUnion haS hx))).1 (hfg a))
  obtain ⟨f₀, hf₀, k, hk, hfk⟩ := mem_sup.1 (mem_poleForms_sup hx he ha a.inChart (skodaOn_level hS hZ hxZ) hZ.fg hXZ
    hj (div_mem_chartForms (ht.mono le_top) a.inChart.1 hf')
    (div_mem hf.2 (pow_mem ((ht.mono le_sup_right).subset a.inChart.1) _)))
  have h₀ : forms C Z (e * T.t ^ j) ≤ LinearMap.ker (Finsupp.lapply a ∘ₗ c) := hu ▸ span_le.2 fun f hf =>
    Finsupp.notMem_support_iff.1 fun h => haS ⟨Finset.mem_biUnion.2 ⟨f, hf, h⟩, ha⟩
  have := hker a (g a - f₀ * a.frame ^ j) (sub_mem (hg a) hf₀.1) (by
    convert sub_mem hk (hfg a) using 1
    rw [← hfk]
    field [ht.ne_zero a.inChart.1])
  rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at this
  exact this.trans (h₀ hf₀)

end Division

open Division in
theorem Tower.finiteOnLevels (T : Tower p F) (hS : Skoda F) (hU : Siegel.Uniqueness p (Fin T.genus))
    {C : Coordinates F d} (hx : ∀ i, C.x i ∈ T.X) (hE : T.EvaluationsSpan) (hP : T.SeparationAtP)
    (hB : T.BoundaryApproximation C) : T.FiniteOnLevels C := by
  obtain ⟨w, ⟨hw, hww⟩, hp, hdiv⟩ := ((frequently_spannedInWeight hE).and_eventually
    ((eventually_hasPeaks hP).and (eventually_mem_mul hS hU (skodaOn_top T hS C)))).exists
  obtain ⟨j₀, hB⟩ := eventually_atTop.1 hB
  filter_upwards [eventually_ge_atTop (j₀ + (d + 2 + d) + w + w)] with j hj e he Λ hΛ Z hZ
  obtain ⟨j, rfl⟩ : ∃ i, j = i + w + w := ⟨j - w - w, by omega⟩
  obtain ⟨Λ, rfl⟩ := Λ.exists_extend
  obtain ⟨c, hc⟩ := exists_isExpansion hw hp hΛ
  have hker := fun (a : Centre T.toPeriodMap) f hf h =>
    hc.eq_zero_of_mem_mul hp hww hΛ (hdiv e (he.mono le_top) j (by omega) _ _ a.inChart f hf h)
  have hboundary : ∀ a, Centre.point a ∉ T.interior → ∀ f ∈ C.topForms (e * T.t ^ (j + w)), c f a = 0 := by
    intro a ha f hf
    obtain ⟨u, hu, hue, happrox⟩ := hB (j + w) (by omega) e he f hf _ ha _ a.inChart
    obtain ⟨v, B, hv, hvp, hbound⟩ := hc.exists_bound hp hΛ a hu hue
    by_contra hne
    obtain ⟨ε, hε, hlt⟩ := exists_pos_mul_lt (v.pos hne) B
    obtain ⟨f', hf', hff'⟩ := happrox v hv hvp ε hε
    have := hker a _ (sub_mem hf (C.sections_le_topForms (K := ⊤) hue (hf'.mem_sections trivial)))
      (div_mem_kernelForms a.inChart hff')
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at this
    exact hlt.not_ge (this ▸ hbound f' ε hf')
  obtain ⟨A, hZA, hXA, hA, -⟩ := T.exists_periodMap hZ
  obtain ⟨P, hfin, hgen, hzero⟩ := hc.exists_finite hS hx he (by omega) hker hboundary hA hXA
  obtain ⟨n, x, rfl⟩ := hfin.fin_embedding
  simp only [Set.forall_mem_range] at hgen hzero
  obtain ⟨m, hm⟩ := exists_eq_sum_evaluations inf_le_left Λ (fun i => (hgen i).2) hzero
  exact ⟨n, _, _, m, hgen, fun f hf => hm f ⟨f.2, sup_le_sup_right hZA _ hf⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer
