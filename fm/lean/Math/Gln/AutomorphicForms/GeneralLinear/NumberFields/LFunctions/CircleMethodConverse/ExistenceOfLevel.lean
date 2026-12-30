import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

namespace EigenvectorTotality
open Spectral

theorem ray_add (s t : ℝ) : (ray (s + t) : GA r E) = ray s * ray t := by
  simp only [ray, add_div, realIdele_add, map_mul]

theorem continuous_ray : Continuous (ray : ℝ → GA r E) := by
  have h : Continuous fun s : ℝ => realIdele E (s / r) := continuous_realIdele.comp (by fun_prop)
  have h2 : Continuous (Matrix.scalar (Fin r) : Adele E → Matrix (Fin r) (Fin r) (Adele E)) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  refine ((Continuous.units_map (Matrix.scalar (Fin r)).toMonoidHom h2).comp h).congr fun s => ?_
  ext1
  simp [ray, Matrix.GeneralLinearGroup.scalar]

theorem detPos_ray [NeZero r] (s : ℝ) : detPos (ray s : GA r E) = s := by
  have : Matrix.GeneralLinearGroup.det (ray s : GA r E) = realIdele E (s / r) ^ r := by
    ext1
    simp [ray, Matrix.GeneralLinearGroup.scalar, Matrix.det_diagonal]
  have h := pos_real (K := E) (s / r)
  rw [detPos, this, QuotientGroup.mk_pow, pos_pow]
  erw [h]
  have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  field_simp

theorem detPos_flat [NeZero r] (g : GA r E) : detPos (flat g) = 0 := by
  rw [flat_apply, detPos_mul, detPos_ray]; ring

theorem flat_ray (g : GA r E) (s : ℝ) : flat g * ray (detPos g + s) = g * ray s := by
  rw [flat_apply, mul_assoc, ← ray_add]; congr 2; ring

theorem detPos_pow (g : GA r E) (k : ℕ) : detPos (g ^ k) = k * detPos g := by
  induction k with
  | zero => simp [detPos_one]
  | succ k ih => rw [pow_succ, detPos_mul, ih]; push_cast; ring

theorem detPos_principal {m : ℕ} {k : GA r E} (hk : k ∈ Spectrum.principal r m E) : detPos k = 0 := by
  obtain ⟨T, hT⟩ := exists_subset_slab_of_isCompact₂ (Spectrum.isCompact_principal (n := r) (N := m) (E := E))
  by_contra h
  obtain ⟨N, hN⟩ := exists_nat_gt (T / |detPos k|)
  have := mem_boundedDeterminantSet_iff.1 (hT (Subgroup.pow_mem _ hk N))
  rw [detPos_pow, abs_mul, Nat.abs_cast] at this
  rw [div_lt_iff₀ (abs_pos.2 h)] at hN
  linarith

theorem InClass.cusp {α : Place E → Fin r → ℂ} {f : GA r E → ℂ} (h : InClass α f) : IsCusp f :=
  h.1.choose_spec.toIsCusp

theorem InClass.bc {α : Place E → Fin r → ℂ} {f : GA r E → ℂ} (h : InClass α f) : Bc f :=
  ⟨(InClass.cusp h).continuous, (InClass.cusp h).bounded⟩

theorem inClass_right {α : Place E → Fin r → ℂ} {f : GA r E → ℂ} (h : InClass α f) (x : GA r E) :
    InClass α fun g => f (g * x) := by
  obtain ⟨⟨S, hS⟩, m, hm, hf⟩ := h
  constructor
  · have hx := eventually_compact x
    rw [eventually_cofinite] at hx
    refine ⟨S ∪ hx.toFinset, (hS.mono Finset.subset_union_left).translate ?_⟩
    simp only [unitsOff, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro p hp
    by_contra hc
    exact hp (Finset.mem_union_right _ (hx.mem_toFinset.2 hc))
  · have hc : Tendsto (fun h : GA r E => x⁻¹ * h * x) (𝓝 1) (𝓝 1) := by
      have : Continuous fun h : GA r E => x⁻¹ * h * x := by fun_prop
      simpa using this.tendsto 1
    obtain ⟨m', hm', hs⟩ := Spectrum.exists_principal_subset (hc.eventually (Spectrum.eventually_principal (E := E) (n := r) hm))
    refine ⟨m', hm', fun κ hκ g => ?_⟩
    have h1 := hs hκ
    have h2 : compArch (x⁻¹ * κ * x) = 1 := by
      rw [map_mul, map_mul, (Spectrum.mem_principal.1 hκ).1]; simp
    simp only [Set.mem_ofPred_eq, h2, map_one, inv_one, one_mul] at h1
    beta_reduce
    rw [← hf _ h1 (g * x)]
    congr 1; group

def prods (r : ℕ) (E : Type) [Field E] [NumberField E] : Set (L2 r E) := {w | ∃ (η : ℝ → ℂ) (α : Place E → Fin r → ℂ) (f : _),
  Continuous η ∧ HasCompactSupport η ∧ InClass α f ∧ Spectral.Rep w fun g => η (detPos g) * f g}

theorem exists_prod {η : ℝ → ℂ} {α : Place E → Fin r → ℂ} {f : GA r E → ℂ} (hη : Continuous η) (hc : HasCompactSupport η)
    (hf : InClass α f) : ∃ w, Rep w fun g => η (detPos g) * f g := by
  obtain ⟨C, hC⟩ := (InClass.cusp hf).bounded
  obtain ⟨D, hD⟩ := hη.bounded_above_of_compact_support hc
  obtain ⟨T, hT⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine exists_rep (memLp_two_of_support_subset_slab (C := D * C) (T := T)
    ((hη.comp continuous_detPos).mul (InClass.cusp hf).continuous).aestronglyMeasurable (fun g => ?_) fun g hg => ?_) fun γ g => ?_
  · rw [norm_mul]; exact mul_le_mul (hD _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hD 0))
  · have := hT (subset_tsupport _ (left_ne_zero_of_mul hg))
    rw [mem_boundedDeterminantSet_iff]; simpa using this
  · rw [detPos_mul, detPos_global, zero_add, (InClass.cusp hf).left]

theorem prods_cusp {w : L2 r E} (hw : w ∈ prods r E) : w ∈ cusp r E := by
  obtain ⟨η, α, f, hη, -, hf, hw⟩ := hw
  refine hw.mem_cusp.2 fun j κ h0 hj hκ => ?_
  rw [constant_conv (φ := fun g => η (detPos g) * f g) hκ ((hη.comp continuous_detPos).mul (InClass.cusp hf).continuous)]
  have : constant j (fun g => η (detPos g) * f g) = fun _ => 0 := by
    ext g
    simp only [constant, detPos_mul, Spectral.detPos_unipotent, zero_add]
    rw [integral_const_mul, (InClass.cusp hf).cuspidal j h0 hj, mul_zero]
  rw [this]; simp [Bounded.conv]

theorem prods_right {w : L2 r E} (hw : w ∈ prods r E) (x : GA r E) : right x w ∈ prods r E := by
  obtain ⟨η, α, f, hη, hc, hf, hw⟩ := hw
  refine ⟨fun t => η (t + detPos x), α, _, by fun_prop, hc.comp_homeomorph (Homeomorph.addRight (detPos x)), inClass_right hf x,
    (hw.right x).congr fun g => by rw [detPos_mul]⟩

theorem prods_weight {w : L2 r E} (hw : w ∈ prods r E) (χ : BoundedContinuousFunction ℝ ℝ) : weight χ w ∈ prods r E := by
  obtain ⟨η, α, f, hη, hc, hf, hw⟩ := hw
  refine ⟨fun t => χ t * η t, α, f, by fun_prop, hc.mul_left, hf, (hw.weight χ).congr fun g => by rw [mul_assoc]⟩

def rest (M : Submodule ℂ (L2 r E)) : Submodule ℂ (L2 r E) := M ⊓ (Submodule.span ℂ (prods r E ∩ M))ᗮ

theorem isClosed_rest {M : Submodule ℂ (L2 r E)} (hc : IsClosed (M : Set (L2 r E))) : IsClosed (rest M : Set (L2 r E)) :=
  hc.inter (Submodule.isClosed_orthogonal _)

theorem stable_rest {M : Submodule ℂ (L2 r E)} (hM : Stable .univ M) : Stable .univ (rest M) := by
  refine hM.inf ⟨fun g _ w hw => ?_, fun χ w hw => ?_⟩
  · rw [mem_orthogonal_span] at hw ⊢
    intro y hy
    rw [← inner_star, unitary_right g]
    exact hw _ ⟨prods_right hy.1 _, hM.1 _ (.inl trivial) _ hy.2⟩
  · rw [mem_orthogonal_span] at hw ⊢
    intro y hy
    rw [← inner_star, star_weight]
    exact hw _ ⟨prods_weight hy.1 _, hM.2 _ _ hy.2⟩

theorem total_of_rest {M : Submodule ℂ (L2 r E)} (hc : IsClosed (M : Set (L2 r E))) (h : rest M = ⊥) :
    M ≤ (Submodule.span ℂ (prods r E ∩ M)).topologicalClosure := by
  have : CompleteSpace M := hc.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  rw [Submodule.mem_orthogonal]
  intro y hy
  have h1 : M.starProjection y ∈ rest M := by
    refine ⟨Submodule.starProjection_apply_mem _ _, ?_⟩
    rw [SetLike.mem_coe, mem_orthogonal_span]
    intro z hz
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hz.2]
    exact mem_orthogonal_span.1 hy z hz
  rw [h, Submodule.mem_bot] at h1
  rw [← Submodule.starProjection_eq_self_iff.2 hw, ← Submodule.inner_starProjection_left_eq_right, h1, inner_zero_left]

def level (r m : ℕ) (E : Type) [Field E] [NumberField E] : Submodule ℂ (L2 r E) where
  carrier := {w | ∀ k ∈ Spectrum.principal r m E, right k w = w}
  add_mem' ha hb k hk := by rw [map_add, ha k hk, hb k hk]
  zero_mem' k _ := map_zero _
  smul_mem' c w hw k hk := by rw [map_smul, hw k hk]

theorem isClosed_level (m : ℕ) : IsClosed (level r m E : Set (L2 r E)) := by
  change IsClosed {w | ∀ k ∈ Spectrum.principal r m E, right k w = w}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (right k).continuous continuous_id

theorem level_map {m : ℕ} {A : Op r E} (hA : ∀ k ∈ Spectrum.principal r m E, Commute A (right k)) {w : L2 r E}
    (hw : w ∈ level r m E) : A w ∈ level r m E := fun k hk => by
  rw [← mul_apply_eq_comp, ← (hA k hk).eq, mul_apply_eq_comp, hw k hk]

def near (r m : ℕ) (E : Type) [Field E] [NumberField E] : Set (GA r E) :=
  {h | (Spectrum.archGL (compArch h))⁻¹ * h ∈ Spectrum.principal r m E}

theorem stable_level (m : ℕ) : Stable (near r m E) (level r m E) := by
  have key : ∀ y, ∀ k ∈ Spectrum.principal r m E, ∀ w ∈ level r m E, right (Spectrum.archGL y * k) w ∈ level r m E := by
    intro y k hk w hw
    rw [map_mul, mul_apply_eq_comp, hw k hk]
    exact level_map (fun k hk => (Spectrum.commute_archGL (Spectrum.mem_principal.1 hk).1 y).map right) hw
  refine ⟨fun g hg w hw => ?_, fun χ w hw => level_map (fun k hk => commute_weight (detPos_principal hk)) hw⟩
  rcases hg with hg | hg
  · simpa using key (compArch g) _ hg w hw
  · have h1 := (Spectrum.principal r m E).inv_mem hg
    have h2 := key (compArch g⁻¹)⁻¹ _ h1 w hw
    rw [(Spectrum.commute_archGL (Spectrum.mem_principal.1 h1).1 _).eq] at h2
    simpa using h2

theorem exists_level {M : Submodule ℂ (L2 r E)} (hc : IsClosed (M : Set (L2 r E))) (hM : ∀ g, ∀ w ∈ M, right g w ∈ M) (h : M ≠ ⊥) :
    ∃ m ≠ 0, ∃ y ∈ M ⊓ level r m E, y ≠ 0 := by
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hpos : 0 < ‖w‖ / 2 := half_pos (norm_pos_iff.2 h0)
  have ht : Tendsto (fun g : GA r E => right g w) (𝓝 1) (𝓝 w) := by simpa using (continuous_right w).tendsto 1
  obtain ⟨m, hm, hs⟩ := Spectrum.exists_principal_subset (ht.eventually (Metric.closedBall_mem_nhds w hpos))
  refine ⟨m, hm, ?_⟩
  let K := Spectrum.principal r m E
  have : CompactSpace K := isCompact_iff_compactSpace.1 Spectrum.isCompact_principal
  let μ : Measure K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  have hcont : Continuous fun k : K => right k.1 w := (continuous_right w).comp continuous_subtype_val
  have hi : Integrable (fun k : K => right k.1 w) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmem : ∫ k : K, right k.1 w ∂μ ∈ (M : Set (L2 r E)) ∩ Metric.closedBall w (‖w‖ / 2) :=
    Convex.integral_mem ((M.restrictScalars ℝ).convex.inter (convex_closedBall _ _)) (hc.inter Metric.isClosed_closedBall)
      (.of_forall fun k => ⟨hM _ _ hw, hs k.2⟩) hi
  refine ⟨_, ⟨hmem.1, fun k hk => ?_⟩, fun h => ?_⟩
  · rw [← ContinuousLinearMap.integral_comp_comm _ hi, ← integral_mul_left_eq_self (fun l : K => right l.1 w) (⟨k, hk⟩ : K)]
    simp only [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
  · have := hmem.2
    rw [h, Metric.mem_closedBall, dist_zero_left] at this
    linarith

end EigenvectorTotality

end GeneralLinearForms.Arcs
