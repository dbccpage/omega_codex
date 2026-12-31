import Gln.Functoriality.Statements.Statements.LanglandsQuotients.UnitaryConstituents
import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.HaarProbability
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Form
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification InducedModule.AveragingAwayFromPlace
section ses
variable {X : Type} (S : (X → ℂ) →ₗ⋆[ℂ] (X → ℂ) →ₗ[ℂ] ℂ)
theorem S_sum (s s' : Finset (X × (X → ℂ))) {a b : X → ℂ} (ha : a = ∑ t ∈ s, a t.1 • t.2) (hb : b = ∑ t ∈ s', b t.1 • t.2) :
    S a b = ∑ t ∈ s, ∑ t' ∈ s', conj (a t.1) * b t'.1 * S t.2 t'.2 := by
  conv_lhs => rw [ha, hb]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem S_der (U U' : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U] [FiniteDimensional ℂ U'] (a b : ℝ → X → ℂ)
    (ha : ∀ t, a t ∈ U) (hb : ∀ t, b t ∈ U') {a' b' : X → ℂ} (da : ∀ x, HasDerivAt (fun t => a t x) (a' x) 0)
    (db : ∀ x, HasDerivAt (fun t => b t x) (b' x) 0) :
    HasDerivAt (fun t => S (a t) (b t)) (S a' (b 0) + S (a 0) b') 0 := by
  obtain ⟨s, -, h⟩ := interp U
  obtain ⟨s', -, h'⟩ := interp U'
  have m := (LocalHarmonicAnalysis.Lr.P.dif (X' := X) U a ha da).1
  have m' := (LocalHarmonicAnalysis.Lr.P.dif (X' := X) U' b hb db).1
  simp only [fun t => S_sum S s s' (h _ (ha t)) (h' _ (hb t)), S_sum S s s' (h _ m) (h' _ (hb 0)),
    S_sum S s s' (h _ (ha 0)) (h' _ m'), ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun t _ => HasDerivAt.fun_sum fun t' _ => ?_
  refine ((((da t.1).star).mul (db t'.1)).mul_const (S t.2 t'.2)).congr_deriv ?_
  simp only [RCLike.star_def]; ring
end ses
section grp
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (S : (H → ℂ) →ₗ⋆[ℂ] (H → ℂ) →ₗ[ℂ] ℂ)
  (C : Subgroup H)
theorem rightTranslate_mul₆ (a b : H) (f : H → ℂ) : rt (a * b) f = rt a (rt b f) := funext fun x => by simp [rt, mul_assoc]
theorem rep {f : H → ℂ} (h : IsRightTranslationFinite C f) : ∃ s : Finset (H × (H → ℂ)), ∀ k ∈ C, rt k f = ∑ t ∈ s, rt k f t.1 • t.2 := by
  have : FiniteDimensional ℂ _ := h
  obtain ⟨s, -, h⟩ := interp (Submodule.span ℂ ((fun k => rt k f) '' (C : Set H)))
  exact ⟨s, fun k hk => h _ (Submodule.subset_span ⟨k, hk, rfl⟩)⟩
theorem S_cont {f f' : H → ℂ} (h : IsRightTranslationFinite C f) (h' : IsRightTranslationFinite C f') (c : Continuous f) (c' : Continuous f') :
    Continuous fun k : C => S (rt k.1 f) (rt k.1 f') := by
  obtain ⟨s, h⟩ := rep C h
  obtain ⟨s', h'⟩ := rep C h'
  simp only [fun k : C => S_sum S s s' (h _ k.2) (h' _ k.2), rt]
  fun_prop
variable [CompactSpace C] [T2Space H]
theorem fubini_integral_eq_zero_of_translate_average_zero {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] {D : C → ℂ} (c : Continuous D) {j : Z → C} (cj : Continuous j)
    (h : ∀ k, ∫ z, D (j z * k) ∂ν = 0) : ∫ k, D k ∂hC C = 0 := by
  have := hC_prob C
  have := integral_integral_swap_of_hasCompactSupport (μ := ν) (ν := hC C) (f := fun z k => D (j z * k))
    (by unfold Function.uncurry; fun_prop) (HasCompactSupport.of_compactSpace _)
  simpa [h, hC_left] using this
def avS (f f' : H → ℂ) : ℂ := ∫ k : C, S (rt k.1 f) (rt k.1 f') ∂hC C
theorem exB (V : Submodule ℂ (H → ℂ)) (hV : ∀ f ∈ V, Continuous f ∧ IsRightTranslationFinite C f) :
    ∃ B : (H → ℂ) →ₗ⋆[ℂ] (H → ℂ) →ₗ[ℂ] ℂ, ∀ f ∈ V, ∀ f' ∈ V, B f f' = avS S C f f' := by
  have i (f f' : V) := hC_int C (S_cont S C (hV _ f.2).2 (hV _ f'.2).2 (hV _ f.2).1 (hV _ f'.2).1)
  have ra (k : H) (a b : H → ℂ) : rt k (a + b) = rt k a + rt k b := rfl
  have rs (k : H) (c : ℂ) (a : H → ℂ) : rt k (c • a) = c • rt k a := rfl
  let B0 : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f f' => avS S C f.1 f'.1)
    (fun a b f => by simp only [avS, Submodule.coe_add, ra, map_add, LinearMap.add_apply]; exact integral_add (i a f) (i b f))
    (fun c a f => by
      simp only [avS, Submodule.coe_smul, rs, LinearMap.map_smulₛₗ, LinearMap.smul_apply]; exact integral_smul _ _)
    (fun f a b => by simp only [avS, Submodule.coe_add, ra, map_add]; exact integral_add (i f a) (i f b))
    (fun c a f => by simp only [avS, Submodule.coe_smul, rs, LinearMap.map_smulₛₗ]; exact integral_smul _ _)
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let p := V.projectionOnto W hW
  refine ⟨(B0.comp p).compl₂ p, fun f hf f' hf' => ?_⟩
  have e (g) (hg : g ∈ V) : p g = ⟨g, hg⟩ := Submodule.projectionOnto_apply_left hW ⟨g, hg⟩
  show B0 (p f) (p f') = _
  rw [e f hf, e f' hf']; rfl
theorem avS_rt_rt (f f' : H → ℂ) {c} (hc : c ∈ C) : avS S C (rt c f) (rt c f') = avS S C f f' := by
  simp only [avS, ← rightTranslate_mul₆]
  exact hC_right C (fun k : C => S (rt k.1 f) (rt k.1 f')) ⟨c, hc⟩
theorem averagedForm_conj_symm {f f' : H → ℂ} (h : ∀ k ∈ C, S (rt k f) (rt k f') = conj (S (rt k f') (rt k f))) :
    avS S C f f' = conj (avS S C f' f) := by
  simp only [avS, ← integral_conj, fun k : C => h k.1 k.2]
theorem averagedForm_self_re_pos {f : H → ℂ} (c : Continuous f) (u : IsRightTranslationFinite C f) (h : ∀ k ∈ C, 0 ≤ (S (rt k f) (rt k f)).re)
    (h' : ∃ k ∈ C, (S (rt k f) (rt k f)).re ≠ 0) : 0 < (avS S C f f).re := by
  have ct := S_cont S C u u c c
  have e : (avS S C f f).re = ∫ k : C, (S (rt k.1 f) (rt k.1 f)).re ∂hC C := (integral_re (hC_int C ct)).symm
  rw [e]
  refine lt_of_le_of_ne (integral_nonneg fun k => h k.1 k.2) fun z => ?_
  obtain ⟨k, hk, n⟩ := h'
  exact n (hC_pos C (Complex.continuous_re.comp ct) (fun k => h k.1 k.2) z.symm ⟨k, hk⟩)
theorem lie_averagedForm_add_eq_mul_of_integral_eq_zero {f f' g g' : H → ℂ} (hf : Continuous f ∧ IsRightTranslationFinite C f) (hf' : Continuous f' ∧ IsRightTranslationFinite C f')
    (hg : Continuous g ∧ IsRightTranslationFinite C g) (hg' : Continuous g' ∧ IsRightTranslationFinite C g') (e : ℂ)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] {j : Z → H} (cj : Continuous j) (jC : ∀ z, j z ∈ C)
    (h : ∀ k ∈ C, ∫ z, (S (rt (j z * k) g) (rt (j z * k) f') + S (rt (j z * k) f) (rt (j z * k) g') -
      e * S (rt (j z * k) f) (rt (j z * k) f')) ∂ν = 0) :
    avS S C g f' + avS S C f g' = e * avS S C f f' := by
  have c1 := S_cont S C hg.2 hf'.2 hg.1 hf'.1
  have c2 := S_cont S C hf.2 hg'.2 hf.1 hg'.1
  have c3 := S_cont S C hf.2 hf'.2 hf.1 hf'.1
  have := fubini_integral_eq_zero_of_translate_average_zero C ν (D := fun k : C => S (rt k.1 g) (rt k.1 f') + S (rt k.1 f) (rt k.1 g') - e * S (rt k.1 f) (rt k.1 f'))
    ((c1.add c2).sub (continuous_const.mul c3)) (j := fun z => ⟨j z, jC z⟩) (cj.subtype_mk _) fun k => h k.1 k.2
  rw [integral_sub (hC_int C (c1.fun_add c2)) (hC_int C (continuous_const.fun_mul c3)), integral_add (hC_int C c1) (hC_int C c2),
    integral_const_mul] at this
  exact sub_eq_zero.1 this
end grp
end InducedModule.Form
end
