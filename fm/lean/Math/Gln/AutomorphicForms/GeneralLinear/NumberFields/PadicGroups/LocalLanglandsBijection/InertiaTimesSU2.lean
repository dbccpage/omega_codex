import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.DegreeAndFrobenius
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DecompositionGroups

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace LocalBijectionSurjective
open BoundedParameterInverseRoots

theorem not_orthogonal {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (A : Subalgebra ℝ C(X, ℝ)) (x₀ : X) (sep : ∀ x ≠ x₀, ∃ f ∈ A, f x ≠ f x₀) (d : C(X, ℝ)) (hd : 0 < d x₀) : ∃ f ∈ A, ∫ x, f x * d x ∂μ ≠ 0 := by
  by_contra! z
  have cl : IsClosed {f : C(X, ℝ) | ∫ x, f x * d x ∂μ = 0} := by
    refine isClosed_eq ?_ continuous_const
    refine ((continuous_integral.comp (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous).comp (continuous_mul_const d)).congr fun f => ?_
    exact integral_congr_ae (ContinuousMap.coeFn_toLp μ (f * d))
  obtain ⟨h, hA, h0, h1, h2⟩ : ∃ h ∈ A, h x₀ = 0 ∧ (∀ x, 0 ≤ h x) ∧ ∀ x ∈ {x | d x ≤ 0}, 1 ≤ h x := by
    refine (isClosed_le d.continuous continuous_const).isCompact.induction_on ⟨0, A.zero_mem, rfl, fun _ => le_rfl, by simp⟩
      (fun s s' e ⟨h, a, b, c, k⟩ => ⟨h, a, b, c, fun x m => k x (e m)⟩) (fun s s' ⟨h, a, b, c, k⟩ ⟨h', a', b', c', k'⟩ => ⟨h + h', A.add_mem a a', by simp [b, b'],
        fun x => add_nonneg (c x) (c' x), fun x m => m.elim (fun m => le_add_of_le_of_nonneg (k x m) (c' x)) fun m => le_add_of_nonneg_of_le (c x) (k' x m)⟩) fun x hx => ?_
    obtain ⟨f, a, b⟩ := sep x fun e => hd.not_ge (e ▸ hx)
    let h : C(X, ℝ) := (2 / (f x - f x₀) ^ 2) • (f - algebraMap ℝ _ (f x₀)) ^ 2
    refine ⟨{y | 1 < h y}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const h.continuous).mem_nhds ?_), h,
      A.smul_mem (A.pow_mem (A.sub_mem a (A.algebraMap_mem _)) 2) _, by simp [h], fun y => ?_, fun y m => le_of_lt m⟩
    · simp [h, sub_ne_zero.2 b]
    · simp only [h, ContinuousMap.smul_apply, ContinuousMap.pow_apply, smul_eq_mul]; positivity
  have k : ∫ x, ((1 - h) ⊔ 0 : C(X, ℝ)) x * d x ∂μ = 0 :=
    closure_minimal (s := (A : Set C(X, ℝ))) z cl (ContinuousMap.sup_mem_subalgebra_closure A ⟨1 - h, A.sub_mem A.one_mem hA⟩ 0)
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀) (by fun_prop) (.of_compactSpace _) (fun x => ?_) (by simp [h0, hd.ne'])).ne' k
  rcases le_or_gt (d x) 0 with e | e
  · simp [h2 x e]
  · exact mul_nonneg (by simp) e.le

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m m' : ℕ}

theorem exists_haar : ∃ μ : Measure (CompletionLanglandsSubgroup t), μ.IsHaarMeasure :=
  have := isCompact_degreeZero.locallyCompactSpace_of_mem_nhds_of_group (isOpen_degreeZero.mem_nhds (deg_one (t := t)))
  ⟨Measure.haar, inferInstance⟩

theorem exists_integral_ne (μ : Measure (CompletionLanglandsSubgroup t)) [μ.IsHaarMeasure] {S : Set (CompletionLanglandsSubgroup t → ℂ)} (c : ∀ f ∈ S, Continuous f) (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ f' ∈ S, f * f' ∈ S) (st : ∀ f ∈ S, star f ∈ S)
    (sep : ∀ g ∈ degreeZero t, g ≠ 1 → ∃ f ∈ S, f g ≠ f 1) {δ : CompletionLanglandsSubgroup t → ℂ} (hδ : Continuous δ) (pos : 0 < (δ 1).re) : ∃ f ∈ S, ∫ g in degreeZero t, f g * conj (δ g) ∂μ ≠ 0 := by
  by_contra! z
  have := isCompact_iff_compactSpace.1 (isCompact_degreeZero (t := t))
  have ms := (isOpen_degreeZero (t := t)).measurableSet
  have := Measure.IsOpenPosMeasure.comap μ (isOpen_degreeZero (t := t)).isOpenEmbedding_subtypeVal
  have : IsFiniteMeasure (μ.comap (Subtype.val : degreeZero t → _)) := ⟨by
    rw [(MeasurableEmbedding.subtype_coe ms).comap_apply, Subtype.coe_image_univ]; exact isCompact_degreeZero.measure_lt_top⟩
  have int {f : CompletionLanglandsSubgroup t → ℂ} (h : Continuous f) : IntegrableOn (fun g => f g * conj (δ g)) (degreeZero t) μ := (h.mul hδ.star).continuousOn.integrableOn_compact isCompact_degreeZero
  have sp (f) (h : f ∈ Submodule.span ℂ S) : Continuous f ∧ ∫ g in degreeZero t, f g * conj (δ g) ∂μ = 0 := by
    induction h using Submodule.span_induction with
    | mem f h => exact ⟨c f h, z f h⟩
    | zero => exact ⟨continuous_zero, by simp⟩
    | add f f' _ _ a b => exact ⟨a.1.add b.1, by simp [add_mul, integral_add (int a.1) (int b.1), a.2, b.2]⟩
    | smul r f _ a => exact ⟨a.1.const_smul r, by simp [mul_assoc, integral_const_mul, a.2]⟩
  have mu {f f'} (h : f ∈ Submodule.span ℂ S) (h' : f' ∈ Submodule.span ℂ S) : f * f' ∈ Submodule.span ℂ S := by
    have := Submodule.mul_mem_mul h h'
    rw [Submodule.span_mul_span] at this
    exact Submodule.span_mono (by rintro _ ⟨f, a, f', b, rfl⟩; exact mul f a f' b) this
  let A : Subalgebra ℝ C(degreeZero t, ℝ) :=
    { carrier := {f | ∃ F ∈ Submodule.span ℂ S, ∀ x, F x.1 = f x}
      mul_mem' := fun ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F * F', mu a a', fun x => by simp [b, b']⟩
      add_mem' := fun ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', add_mem a a', fun x => by simp [b, b']⟩
      algebraMap_mem' := fun r => ⟨(r : ℂ) • 1, Submodule.smul_mem _ _ (Submodule.subset_span one), fun x => by simp⟩ }
  obtain ⟨f, ⟨F, a, b⟩, e⟩ := not_orthogonal (μ.comap Subtype.val) A ⟨1, deg_one⟩ (fun x hx => by
    obtain ⟨f, a, b⟩ := sep x x.2 fun e => hx (Subtype.ext e)
    have k {f} (a : f ∈ S) (r : ℂ) : f - r • 1 ∈ Submodule.span ℂ S := sub_mem (Submodule.subset_span a) (Submodule.smul_mem _ _ (Submodule.subset_span one))
    have := c f a
    exact ⟨⟨fun y => normSq (f y - f 1), by fun_prop⟩, ⟨_, mu (k a (f 1)) (k (st f a) (conj (f 1))), fun y => by simp [← mul_conj]⟩, by simpa [sub_eq_zero] using b⟩)
    ⟨fun x => (δ x).re, by fun_prop⟩ pos
  refine e ?_
  have := integral_re (int (sp F a).1)
  rw [(sp F a).2, ← integral_subtype_comap ms] at this
  simpa [b] using this

theorem zeta_separates {R : Family} (H : GoodFieldModel.IsRecAt K R) (g : CompletionLanglandsSubgroup t) (hg : g.1.1 ≠ 1) : ∃ γ, IsWeaklyAutomorphic γ ∧ R t γ g ≠ R t γ 1 := by
  let ι : GaussianFoundations.Motives.Qbar →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  obtain ⟨a, ha⟩ : ∃ a, g.1.1 • ι a ≠ ι a := by
    by_contra! z
    refine hg (QuaternionForms.Local.gal_injective (QuaternionForms.Weil.restrict_injective ι ?_))
    rw [map_one, map_one]
    exact AlgEquiv.ext fun a => ι.injective ((QuaternionForms.PadicAbsoluteGaloisGroup.restrict_apply ι _ a).trans (z a))
  let := t.toAlgebra
  have : IsScalarTower ℚ K (PadicAlgCl p) := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let E := IntermediateField.adjoin K {ι a}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom ι).tower_top K).isIntegral
  have : NumberField E := .of_module_finite K E
  refine ⟨_, (H.zeta E).1, ?_⟩
  rw [(H.zeta E).2 p t g g.2, (H.zeta E).2 p t 1 (CompletionLanglandsSubgroup t).one_mem, Ne, Nat.cast_inj]
  refine (Finset.card_lt_card ⟨fun t' h => ?_, fun h => ha ?_⟩).ne
  · simp only [Finset.mem_filter] at h ⊢
    exact ⟨h.1, h.2.1, (CompletionLanglandsSubgroup t').one_mem⟩
  · have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ E.val.toRingHom, rfl, Subgroup.one_mem _⟩))).2.2
    exact Subgroup.mem_iInf.1 this (IntermediateField.AdjoinSimple.gen K (ι a))

end LocalBijectionSurjective

end GeneralLinearForms.LocalBijection
