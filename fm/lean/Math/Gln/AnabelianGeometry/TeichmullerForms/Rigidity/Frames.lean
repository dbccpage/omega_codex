import Gln.AnabelianGeometry.TeichmullerForms.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Rigidity Module

variable {g : ℕ}

instance Curve.isFunctionField (C : Curve g) : IsFunctionField Qbar C.F := ⟨C.finite⟩

section differentials
variable {F 𝕜 : Type} [Field F] [Algebra Qbar F] [IsFunctionField Qbar F] [Field 𝕜] {x : F}

theorem differential_eq (ι : Qbar →+* 𝕜) (m : ℕ) (hx : Transcendental Qbar x) (u y : F) :
    differential ι m u y = differential ι m (u * derivative Qbar x y ^ m) x := by
  funext φ
  simp only [differential, laurent_derivative_map φ.1 φ.2 hx y, map_mul, map_pow, mul_pow, mul_assoc]

omit [IsFunctionField Qbar F] in
theorem differential_sum_smul (ι : Qbar →+* 𝕜) (m : ℕ) {I : Type*} (s : Finset I) (c : I → Qbar)
    (u : I → F) (x : F) :
    differential ι m (∑ j ∈ s, c j • u j) x = ∑ j ∈ s, ι (c j) • differential ι m (u j) x := by
  funext φ
  simp only [differential, map_sum, Algebra.smul_def (A := F), map_mul, φ.2, Finset.sum_mul,
    Finset.sum_apply, Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, mul_assoc]

@[simps] def differentialMap (m : ℕ) (x : F) : F →ₗ[Qbar] Arc F (.id Qbar) → LaurentSeries Qbar where
  toFun u := differential _ m u x
  map_add' u u' := funext fun φ => by simp only [differential, map_add, add_mul, Pi.add_apply]
  map_smul' c u := by
    simpa using differential_sum_smul (.id Qbar) m {()} (fun _ => c) (fun _ => u) x

omit [IsFunctionField Qbar F] in
theorem coe_differentialMap (m : ℕ) (x : F) :
    ⇑(differentialMap m x) = fun u => differential (.id Qbar) m u x := rfl

theorem Rigidity.Place.exists_arc (v : Place Qbar F) {t : F} (ht : v.ord t = 1) :
    ∃ φ : Arc F (.id Qbar), (∀ f, (φ.1 f).order = v.ord f) ∧
      ∀ m u x, differential _ m u x φ = φ.1 (u * derivative Qbar t x ^ m) := by
  obtain ⟨φ, hc, hd, ho⟩ := v.exists_expansion_derivative ht
  exact ⟨⟨φ, hc⟩, ho, fun m u x => by simp only [differential, map_mul, map_pow, hd]⟩

theorem Arc.exists_place_order_nonneg {ι : Qbar →+* 𝕜} (φ : Arc F ι) :
    ∃ v : Place Qbar F, ∀ f ∈ v.ring, 0 ≤ (φ.1 f).order := by
  let V := (HahnSeries.addVal ℤ 𝕜).toValuation.valuationSubring.comap φ.1
  have hV (f : F) : f ∈ V ↔ 0 ≤ (φ.1 f).order := HahnSeries.zero_le_orderTop_iff
  by_cases h : V = ⊤
  · exact ⟨Classical.arbitrary _, fun f _ => (hV f).1 (h ▸ ValuationSubring.mem_top f)⟩
  · exact ⟨⟨V, h, fun c => by rw [hV, φ.2, HahnSeries.order_C]⟩, fun f => (hV f).1⟩

theorem differentialMap_injective (m : ℕ) (hx : Transcendental Qbar x) :
    Function.Injective (differentialMap m x) := fun u u' h => by
  let v : Place Qbar F := Classical.arbitrary _
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  obtain ⟨φ, -, hφ⟩ := v.exists_arc ht
  have h0 := (derivative_ne_zero_iff (v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero))).2 hx
  exact mul_right_cancel₀ (pow_ne_zero m h0) <| φ.1.injective <| by
    simpa only [differentialMap_apply, hφ] using congrFun h φ

theorem coeff_differential_eq_zero {ι : Qbar →+* 𝕜} {m : ℕ} {u : F} (hx : Transcendental Qbar x)
    (hu : u ∈ sections (m • canonicalDivisor Qbar x)) (φ : Arc F ι) {n : ℤ} (hn : n < 0) :
    (differential ι m u x φ).coeff n = 0 := by
  obtain ⟨v, hv⟩ := φ.exists_place_order_nonneg
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  rw [differential_eq ι m (v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero))]
  refine laurent_order_nonneg_iff.1 (HahnSeries.zero_le_orderTop_iff.1 ?_) n hn
  rw [differential, HahnSeries.orderTop_mul]
  refine add_nonneg ?_ ?_ <;> rw [HahnSeries.zero_le_orderTop_iff]
  · exact hv _ ((mem_sections_smul_canonicalDivisor hx).1 hu v t ht)
  · rw [HahnSeries.order_pow]
    exact nsmul_nonneg (laurent_order_derivative_nonneg (hv t (v.ord_nonneg_iff.1 (by omega)))) m

theorem holomorphic_eq_map (m : ℕ) (hx : Transcendental Qbar x) :
    holomorphic F m = (sections (m • canonicalDivisor Qbar x)).map (differentialMap m x) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨⟨u, y, rfl⟩, h⟩
    rw [differential_eq _ m hx] at h ⊢
    refine ⟨_, (mem_sections_smul_canonicalDivisor hx).2 fun v t ht => ?_, rfl⟩
    obtain ⟨φ, ho, hφ⟩ := v.exists_arc ht
    rw [← v.ord_nonneg_iff, ← ho, ← hφ]
    exact laurent_order_nonneg_iff.2 (h φ)
  · rintro _ ⟨u, hu, rfl⟩
    exact Submodule.subset_span ⟨⟨u, x, rfl⟩, fun φ _ => coeff_differential_eq_zero hx hu φ⟩

variable (F) in
theorem rank_holomorphic_one : Module.rank Qbar (holomorphic F 1) = genus Qbar F := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := Qbar) (F := F)
  rw [holomorphic_eq_map 1 hx, one_smul, ← finrank_sections_canonicalDivisor hx, finrank_eq_rank]
  exact (Submodule.equivMapOfInjective _ (differentialMap_injective 1 hx) _).rank_eq.symm

variable (F) in
abbrev Curve.of (h : Rigidity.genus Qbar F = g) : Curve g :=
  { F, finite := IsFunctionField.exists_transcendental, genus := h ▸ rank_holomorphic_one F }

end differentials

namespace Curve
variable {C : Curve g}

theorem genus_eq (C : Curve g) : Rigidity.genus Qbar C.F = g :=
  Nat.cast_injective ((rank_holomorphic_one C.F).symm.trans C.genus)

theorem finrank_sections_smul (hg : 2 ≤ g) {x : C.F} (hx : Transcendental Qbar x) {m : ℕ} (hm : 2 ≤ m) :
    finrank Qbar (sections (m • canonicalDivisor Qbar x)) = (2 * m - 1) * (g - 1) := by
  have h := finrank_sections_of_lt (D := m • canonicalDivisor Qbar x)
  rw [map_nsmul, degree_canonicalDivisor hx, C.genus_eq, nsmul_eq_mul] at h
  zify [show 1 ≤ 2 * m by omega, show 1 ≤ g by omega]
  linear_combination h (lt_mul_left (by omega) (by omega))

theorem finrank_sections_two_smul (hg : 2 ≤ g) {x : C.F} (hx : Transcendental Qbar x) :
    finrank Qbar (sections (2 • canonicalDivisor Qbar x)) = 3 * g - 3 := by
  rw [finrank_sections_smul hg hx le_rfl]
  omega

theorem Frame.transcendental (q : C.Frame) (hg : 2 ≤ g) : Transcendental Qbar q.x := fun h => by
  obtain ⟨x, hx, -⟩ := C.finite
  refine q.independent.ne_zero ⟨0, by omega⟩ ?_
  rw [differential_eq _ 2 hx, derivation_eq_zero_of_isAlgebraic _ h, zero_pow two_ne_zero, mul_zero]
  exact (differentialMap 2 x).map_zero

theorem Frame.linearIndependent (q : C.Frame) : LinearIndependent Qbar q.u :=
  .of_comp (differentialMap 2 q.x) q.independent

theorem Frame.span_eq (q : C.Frame) (hg : 2 ≤ g) :
    .span Qbar (Set.range q.u) = sections (2 • canonicalDivisor Qbar q.x) := by
  refine Submodule.map_injective_of_injective (differentialMap_injective 2 (q.transcendental hg)) ?_
  rw [← holomorphic_eq_map 2 (q.transcendental hg), Submodule.map_span, ← Set.range_comp]
  exact q.span

theorem exists_frame_eq (hg : 2 ≤ g) {x : C.F} (hx : Transcendental Qbar x) {u : Fin (3 * g - 3) → C.F}
    (hu : LinearIndependent Qbar u) (h : ∀ i, u i ∈ sections (2 • canonicalDivisor Qbar x)) :
    ∃ q : C.Frame, q.x = x ∧ q.u = u := by
  have hs : .span Qbar (Set.range u) = sections (2 • canonicalDivisor Qbar x) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 h)) <| by
      rw [finrank_span_eq_card hu, finrank_sections_two_smul hg hx, Fintype.card_fin]
  have hi := hu.map_injOn (differentialMap 2 x) (differentialMap_injective 2 hx).injOn
  refine ⟨⟨x, u, hi, ?_⟩, rfl, rfl⟩
  rw [holomorphic_eq_map 2 hx, ← hs, Submodule.map_span, ← Set.range_comp]
  rfl

theorem nonempty_frame (C : Curve g) (hg : 2 ≤ g) : Nonempty C.Frame := by
  obtain ⟨x, hx, -⟩ := C.finite
  let b := finBasisOfFinrankEq _ _ (finrank_sections_two_smul hg hx)
  exact (exists_frame_eq hg hx (b.linearIndependent.map' _ (Submodule.ker_subtype _))
    fun i => (b i).2).nonempty

theorem Frame.differential_eq_sum_iff (q : C.Frame) (hg : 2 ≤ g) (u x : C.F) (c : Fin (3 * g - 3) → Qbar) :
    differential (.id Qbar) 2 u x = ∑ j, c j • differential _ 2 (q.u j) q.x ↔
      u * derivative Qbar q.x x ^ 2 = ∑ j, c j • q.u j := by
  rw [differential_eq _ 2 (q.transcendental hg),
    ← (differentialMap_injective 2 (q.transcendental hg)).eq_iff]
  simp only [coe_differentialMap, differential_sum_smul, RingHom.id_apply]

theorem Frame.differential_eq_sum (q : C.Frame) (hg : 2 ≤ g) {u x : C.F} {c : Fin (3 * g - 3) → Qbar}
    (h : differential (.id Qbar) 2 u x = ∑ j, c j • differential _ 2 (q.u j) q.x) {𝕜 : Type} [Field 𝕜]
    (ι : Qbar →+* 𝕜) : differential ι 2 u x = ∑ j, ι (c j) • differential ι 2 (q.u j) q.x := by
  rw [differential_eq ι 2 (q.transcendental hg), (q.differential_eq_sum_iff hg u x c).1 h,
    differential_sum_smul]

theorem Frame.linearIndependent_sum_iff (q : C.Frame) (M : Matrix _ _ Qbar) :
    LinearIndependent Qbar (fun i => ∑ j, M i j • differential (.id Qbar) 2 (q.u j) q.x) ↔
      M.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← M.isUnit_iff_isUnit_det, ← M.linearIndependent_rows_iff_isUnit]
  have h := LinearMap.linearIndependent_iff_of_injOn (v := M.row) _
    q.independent.fintypeLinearCombination_injective.injOn
  simpa only [Function.comp_def, Fintype.linearCombination_apply, Matrix.row_apply] using h

theorem Frame.exists_matrix (q q' : C.Frame) : ∃ M : Matrix _ _ Qbar, M.det ≠ 0 ∧
    ∀ i, differential (.id Qbar) 2 (q'.u i) q'.x = ∑ j, M i j • differential _ 2 (q.u j) q.x := by
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Qbar).1 <|
    (q'.span.trans q.span.symm).le (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨.of M, (q.linearIndependent_sum_iff _).1 (by simpa only [Matrix.of_apply, hM] using q'.independent),
    fun i => (hM i).symm⟩

theorem Frame.exists_frame_of_matrix (q : C.Frame) {M : Matrix _ _ Qbar} (hM : M.det ≠ 0) :
    ∃ q' : C.Frame, q'.x = q.x ∧ (∀ i, q'.u i = ∑ j, M i j • q.u j) ∧
      ∀ i, differential (.id Qbar) 2 (q'.u i) q'.x = ∑ j, M i j • differential _ 2 (q.u j) q.x := by
  have h := (q.linearIndependent_sum_iff M).2 hM
  refine ⟨⟨q.x, fun i => ∑ j, M i j • q.u j, ?_, ?_⟩, rfl, fun _ => rfl, fun i => ?_⟩ <;>
    simp only [differential_sum_smul, RingHom.id_apply]
  · exact h
  have := FiniteDimensional.span_of_finite Qbar
    (Set.finite_range fun i => differential (.id Qbar) 2 (q.u i) q.x)
  rw [← q.span]
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    ((finrank_span_eq_card h).trans (finrank_span_eq_card q.independent).symm)
  exact (Submodule.mem_span_range_iff_exists_fun Qbar).2 ⟨M i, rfl⟩

end Curve
end MainClauses.AnabelianReciprocity.Forms
