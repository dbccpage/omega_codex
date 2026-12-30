import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory Topology
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace zero
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

def T (y : Γ) : (Γ → ℂ) →ₐ[ℂ] (Γ → ℂ) := AlgHom.pi fun x => Pi.evalAlgHom ℂ _ (y * x)

theorem exists_space {F : Γ → ℂ} (h : F ∈ coeffs Γ) :
    ∃ A : Submodule ℂ (Γ → ℂ), F ∈ A ∧ A.FG ∧ (∀ f ∈ A, Continuous f) ∧ ∀ y, ∀ f ∈ A, T y f ∈ A := by
  induction h using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨d, ρ, a, b, rfl⟩ := h
    refine ⟨.span ℂ (Set.range fun a x => (ρ x).1 a b), Submodule.subset_span ⟨a, rfl⟩, Submodule.fg_span (Set.finite_range _), fun f h => ?_, fun y f h => ?_⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h
      rw [Finset.sum_fn]
      exact continuous_finsetSum _ fun a _ => ((continuous_subtype_val.comp ρ.continuous).matrix_elem a b).const_smul (c a)
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h
      rw [map_sum]
      refine sum_mem fun a _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun e => (ρ y).1 a e, funext fun x => ?_⟩)
      simp [T, Matrix.mul_apply]
  | algebraMap r =>
    refine ⟨1, Submodule.algebraMap_mem r, by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _, fun f h => ?_, fun y f h => ?_⟩ <;>
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 h
    · exact continuous_const
    · exact Submodule.algebraMap_mem r
  | add f g _ _ p q =>
    obtain ⟨A, m, fg, c, s⟩ := p
    obtain ⟨B, m', fg', c', s'⟩ := q
    refine ⟨A ⊔ B, Submodule.add_mem_sup m m', fg.sup fg', fun f h => ?_, fun y f h => ?_⟩ <;> obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    · exact (c a ha).add (c' b hb)
    · exact map_add (T y) a b ▸ Submodule.add_mem_sup (s y a ha) (s' y b hb)
  | mul f g _ _ p q =>
    obtain ⟨A, m, fg, c, s⟩ := p
    obtain ⟨B, m', fg', c', s'⟩ := q
    exact ⟨A * B, Submodule.mul_mem_mul m m', fg.mul fg', fun f h => Submodule.mul_induction_on h (fun a ha b hb => (c a ha).mul (c' b hb)) fun _ _ => .add,
      fun y f h => Submodule.mul_induction_on h (fun a ha b hb => map_mul (T y) a b ▸ Submodule.mul_mem_mul (s y a ha) (s' y b hb))
        fun a b p q => map_add (T y) a b ▸ add_mem p q⟩

variable [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

theorem exists_component {F : Γ → ℂ} (h : F ∈ coeffs Γ) {C : Set Γ} (hC : IsClosed C) (pos : μ (C ∩ {x | F x = 0}) ≠ 0) :
    ∃ x ∈ C, ∀ z ∈ connectedComponent x, F z = 0 := by
  obtain ⟨A, m, fg, c, s⟩ := exists_space h
  have := Module.Finite.iff_fg.2 fg
  let Z (W : Submodule ℂ A) : Set Γ := {x | ∀ f ∈ W, f.1 x = 0}
  have cl (W) : IsClosed (Z W) := by
    simp only [Z, Set.ofPred_forall]
    exact isClosed_biInter (s := (W : Set A)) fun (f : A) _ => isClosed_eq (c f.1 f.2) continuous_const
  obtain ⟨W, ⟨mF, p⟩, mx⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : Submodule ℂ A | ⟨F, m⟩ ∈ W ∧ μ (C ∩ Z W) ≠ 0}
    ⟨ℂ ∙ ⟨F, m⟩, Submodule.mem_span_singleton_self _, fun z => pos (measure_mono_null (Set.inter_subset_inter_right _ (by
      intro x (e : F x = 0) f hf
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
      simp [e])) z)⟩
  have near : ∀ᶠ y in 𝓝 (1 : Γ), ∀ x ∈ Z W, y⁻¹ * x ∈ Z W := by
    filter_upwards [eventually_nhds_one_measure_smul_sdiff_lt (μ := μ) (hC.inter (cl W)).isCompact (hC.inter (cl W)) p] with y hy x hx f hf
    let t : A →ₗ[ℂ] A := (T y⁻¹).toLinearMap.restrict (s _)
    have : W ⊔ W.map t = W := by
      refine (le_sup_left.eq_of_not_lt (mx _ ⟨Submodule.mem_sup_left mF, fun z => hy.ne ?_⟩)).symm
      rw [← measure_smul μ y (C ∩ Z W), ← Set.sdiff_self_inter]
      refine measure_sdiff_null (measure_mono_null ?_ z)
      rintro _ ⟨⟨u, hu, rfl⟩, k, l⟩
      refine ⟨k, fun f hf => ?_⟩
      obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hf
      have := l a ha
      simp_all [t, T, hu.2 b hb]
    exact hx (t f) (this ▸ Submodule.mem_sup_right (Submodule.mem_map_of_mem hf))
  have op : IsOpen (Z W) := isOpen_iff_mem_nhds.2 fun x hx => by
    have : Tendsto (fun z : Γ => x * z⁻¹) (𝓝 x) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (mul_inv_cancel x)
    filter_upwards [this.eventually near] with z k
    simpa using k x hx
  obtain ⟨x, k, l⟩ := nonempty_of_measure_ne_zero p
  exact ⟨x, k, fun z hz => IsClopen.connectedComponent_subset ⟨cl W, op⟩ l hz _ mF⟩

omit [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] in
theorem measure_cosets (H : Subgroup Γ) (o : IsOpen (H : Set Γ)) [Finite (Γ ⧸ H)] (P : Γ ⧸ H → Prop) :
    μ.real {x | P x} = Nat.card {c // P c} / Nat.card (Γ ⧸ H) := by
  have := Fintype.ofFinite (Γ ⧸ H)
  have e (x : Γ) : ((↑) : Γ → Γ ⧸ H) ⁻¹' {↑x} = (x⁻¹ * ·) ⁻¹' H := by ext z; simp [← QuotientGroup.eq, eq_comm]
  have k (P : Γ ⧸ H → Prop) : μ.real {x | P x} = Nat.card {c // P c} * μ.real H := by
    have := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ.filter P) (f := ((↑) : Γ → Γ ⧸ H))
      (fun c _ => c.induction_on fun x => e x ▸ (o.preimage (by fun_prop)).measurableSet)
    rw [Finset.sum_congr rfl (g := fun _ => μ.real H) fun c _ => QuotientGroup.induction_on c fun x => by rw [e, Measure.real, measure_preimage_mul]; rfl] at this
    simpa [Fintype.card_subtype] using this.symm
  have := k fun _ => True
  rw [k, eq_div_iff (by exact_mod_cast Nat.card_pos.ne'), mul_assoc, mul_comm (μ.real _)]
  simp only [Set.ofPred_true, probReal_univ, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at this
  rw [← this, mul_one]

variable {K : Type} [Field K] [NumberField K]
open ModelCorollaries.Statement.SatoTateLaw₂ in
theorem mean_real {a : Pl K → ℝ} {m : ℝ} : HasMean (fun v => (a v : ℂ)) m ↔ Tendsto (fun x => (∑ v ∈ primes K x, a v) / (primes K x).card) atTop (𝓝 m) := by
  rw [hasMean_iff, ← tendsto_ofReal_iff]; push_cast; rfl

theorem squeeze {a b : Pl K → ℝ} {c : ℕ → Pl K → ℝ} {m : ℝ} {r : ℕ → ℝ} (ab : ∀ v, a v ≤ b v) (bc : ∀ j v, b v ≤ c j v) (ha : HasMean (fun v => (a v : ℂ)) m)
    (hc : ∀ j, HasMean (fun v => (c j v : ℂ)) (r j)) (hr : Tendsto r atTop (𝓝 m)) : HasMean (fun v => (b v : ℂ)) m := by
  simp only [mean_real] at *
  refine tendsto_order.2 ⟨fun s h => (ha.eventually_const_lt h).mono fun x k => k.trans_le (by gcongr; apply ab), fun s h => ?_⟩
  obtain ⟨j, hj⟩ := (hr.eventually_lt_const h).exists
  exact ((hc j).eventually_lt_const hj).mono fun x k => k.trans_le' (by gcongr; apply bc)
end zero

open zero in
theorem s_zero (K : Type) [Field K] [NumberField K] : ForLie fun Γ _ _ _ => St_zero K Γ := by
  intro Γ _ _ _ _ _ _ g eg F hF cf
  borelize Γ
  obtain ⟨μ, _, _⟩ := ST.exists_haar (G := Γ)
  have o := GaussianFoundations.Lie.isOpen_component Γ
  have := GaussianFoundations.Lie.finite_components (G := Γ)
  have := GaussianFoundations.Lie.normal_component (G := Γ)
  have := QuotientGroup.discreteTopology o
  have cF : Continuous F := have ⟨_, m, _, c, _⟩ := exists_space hF; c _ m
  let P (c : Γ ⧸ connectedComponentOfOne Γ) : Prop := ∀ x : Γ, ↑x = c → F x = 0
  have cl : IsClopen {x : Γ | P x} := (isClopen_discrete {c | P c}).preimage QuotientGroup.continuous_mk
  have ae : ∀ᵐ x ∂μ, F x = 0 → P x := by
    by_contra n
    obtain ⟨x, k, l⟩ := exists_component μ hF cl.compl.isClosed fun z => n (measure_mono_null (fun x k => by simpa [and_comm] using k) z)
    refine k fun z e => l z ?_
    have := (continuous_const_mul x).image_connectedComponent_subset 1 ⟨_, QuotientGroup.eq.1 e.symm, rfl⟩
    simpa using this
  have law (f : Γ → ℝ) (c : Continuous f) (k : ∀ x y, f (x * y * x⁻¹) = f y) : HasMean (fun v => (f (g v) : ℂ)) (∫ x, f x ∂μ :) :=
    integral_complex_ofReal (μ := μ) ▸ eg.law μ (fun x => f x) (by fun_prop) fun x y => by rw [k]
  have cj (x y : Γ) (h : P y) : P (x * y * x⁻¹ :) := fun z e => by
    have := cf x⁻¹ z
    rw [← this]
    exact h _ (by simp [e, mul_assoc])
  have := squeeze (b := fun v => if F (g v) = 0 then 1 else 0) (fun v => ?_) (fun j v => ?_)
    (law ({x : Γ | P x}.indicator 1) (cl.continuous_indicator continuous_const) fun x y => if_congr ⟨fun h => by simpa [mul_assoc] using cj x⁻¹ _ h, cj x y⟩ rfl rfl)
    (fun j : ℕ => law (fun x => max 0 (1 - j * ‖F x‖)) (by fun_prop) fun x y => by rw [cf])
    (tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
      (fun j => .of_forall fun x => ?_) (ae.mono fun x k => ?_))
  · rw [integral_indicator_one cl.isOpen.measurableSet, measure_cosets μ _ o P] at this
    simpa [Density, apply_ite Complex.ofReal] using this
  · by_cases h : P (g v)
    · simp [h, h _ rfl]
    · rw [Set.indicator_of_notMem (s := {x : Γ | P x}) h]; positivity
  · split_ifs with h <;> simp [h]
  · rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  · by_cases h : F x = 0
    · simp [h, k h]
    · rw [Set.indicator_of_notMem fun p : P x => h (p x rfl)]
      exact tendsto_const_nhds.congr' (((tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 h)).eventually_ge_atTop 1).mono fun j e => (max_eq_left (sub_nonpos.2 e)).symm)

end GeneralLinearForms.Link.SatoTateComponents
