import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory Topology
open ModelCorollaries.Statement (HasMean Equidistributed Rep mat mat_inv mat_apply)
open Subgroup (connectedComponentOfOne)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr traceNormSq)

instance lie_subgroup {J : Type} [Fintype J] {n : J → ℕ} (G : Subgroup (UnitaryGroupProduct₂ n)) : GaussianFoundations.Lie.IsLie G :=
  have (i : J) : GaussianFoundations.Lie.IsLie (unitaryGroup (Fin (n i)) ℂ) := .unitaryGroup
  have : GaussianFoundations.Lie.IsLie (UnitaryGroupProduct₂ n) := .pi
  .subgroup G
instance metrizable_subgroup {J : Type} [Fintype J] {n : J → ℕ} (G : Subgroup (UnitaryGroupProduct₂ n)) : TopologicalSpace.MetrizableSpace G := inferInstance
attribute [instance] GaussianFoundations.Lie.normal_component GaussianFoundations.Lie.finite_components

theorem exists_proj {d : ℕ} (V : Submodule ℂ (Fin d → ℂ)) : ∃ M : Matrix (Fin d) (Fin d) ℂ, Mᴴ = M ∧ (∀ x, M *ᵥ x ∈ V) ∧ ∀ x ∈ V, M *ᵥ x = x := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := V.comap (WithLp.linearEquiv 2 ℂ _).toLinearMap
  obtain ⟨M, e⟩ := (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).surjective W.starProjection
  have k (x : Fin d → ℂ) : M *ᵥ x = (W.starProjection (WithLp.toLp 2 x)).ofLp := by rw [← e]; rfl
  refine ⟨M, (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).injective ?_, fun x => ?_, fun x h => ?_⟩
  · have := map_star (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M
    erw [e] at this ⊢
    exact this.trans (isSelfAdjoint_starProjection W)
  · rw [k]; exact W.starProjection_apply_mem _
  · rw [k, Submodule.starProjection_eq_self_iff.2 (show WithLp.toLp 2 x ∈ W from h)]

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} {ρ : Rep Γ d}
theorem irr_of_schur (hd : 0 < d) (s : Automorphic.Curve.Schur (mat ρ)) : Irr ρ := by
  refine ⟨hd, fun V st => ?_⟩
  obtain ⟨M, h, m, f⟩ := exists_proj V
  have k (g : Γ) : M * mat ρ g * M = mat ρ g * M := ext_of_mulVec_single fun i => by
    simp only [← mulVec_mulVec]; exact f _ (st g _ (m _))
  obtain ⟨c, rfl⟩ := s M fun g => by
    have := congr($(k g⁻¹)ᴴ)
    simp only [conjTranspose_mul, h, mat_inv, conjTranspose_conjTranspose, ← Matrix.mul_assoc] at this
    exact this.symm.trans (k g)
  simp only [smul_mulVec, one_mulVec] at m f
  by_cases z : c = 0
  · exact .inl (eq_bot_iff.2 fun x hx => by simpa [z, eq_comm] using f x hx)
  · exact .inr (eq_top_iff.2 fun x _ => (V.smul_mem_iff z).1 (m x))

theorem irr_iff_mean (hd : 0 < d) : Irr ρ ↔ Mean (fun u => traceNormSq (ρ u)) 1 := by
  refine ⟨ST.Irr.mean, fun h => irr_of_schur hd fun M c => ?_⟩
  have := NeZero.of_pos hd
  obtain ⟨V, mem, m⟩ := SteinbergRankThree.Full.Input.mean_mul (mat_inv ρ) (mat_inv ρ)
  have r : Module.finrank ℂ V = 1 := by exact_mod_cast m.unique h
  have o : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ V := (mem _).2 fun g => by simp only [Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' ⟨1, o⟩ (by simp)).1 r
    ⟨M, (mem _).2 fun g => by rw [← (c g).eq, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]⟩
  exact ⟨c, congr(($e).1).symm⟩
end

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
abbrev Cmp (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] := Γ ⧸ connectedComponentOfOne Γ

theorem component_le_of_isOpen {H : Subgroup Γ} (o : IsOpen (H : Set Γ)) : connectedComponentOfOne Γ ≤ H :=
  IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen o, o⟩ H.one_mem
theorem component_le {H : Subgroup Γ} [H.FiniteIndex] (c : IsClosed (H : Set Γ)) : connectedComponentOfOne Γ ≤ H :=
  component_le_of_isOpen (H.isOpen_of_isClosed_of_finiteIndex c)
theorem preimage_component (e : Γ ≃ₜ Γ) (x : Γ) : e ⁻¹' connectedComponent (e x) = connectedComponent x :=
  Set.Subset.antisymm (fun y h => by simpa using e.symm.continuous.image_connectedComponent_subset _ ⟨_, h, rfl⟩)
    fun y h => e.continuous.image_connectedComponent_subset _ ⟨_, h, rfl⟩
theorem mem_component {x y : Γ} : y ∈ connectedComponent x ↔ x⁻¹ * y ∈ connectedComponentOfOne Γ := by
  rw [← preimage_component (Homeomorph.mulLeft x⁻¹)]; simp [connectedComponentOfOne]
theorem mem_component' {x y : Γ} : y ∈ connectedComponent x ↔ (y : Cmp Γ) = x := by
  rw [mem_component, ← QuotientGroup.eq, eq_comm]
theorem component_congr {x y : Γ} (h : (x : Cmp Γ) = y) : connectedComponent x = connectedComponent y := (connectedComponent_eq (mem_component'.2 h)).symm

variable [CompactSpace Γ]
theorem eq_zero_of_equidistributed {K : Type} [Field K] [NumberField K] {g : Pl K → Γ} (h : Equidistributed g) {F : Γ → ℂ} (c : Continuous F) (cl : IsClassFun F)
    (z : ∀ᶠ v in cofinite, F (g v) = 0) (x : Γ) : F x = 0 := by
  borelize Γ
  obtain ⟨μ, _, _⟩ := ST.exists_haar Γ
  have m := ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (b := fun _ => 0) (h.law μ (fun x => (‖F x‖ : ℂ)) (by fun_prop) fun x y => by rw [cl]) (z.mono fun v e => by simp [e])
  have : ∫ x, (‖F x‖ : ℂ) ∂μ = 0 := tendsto_nhds_unique m (by simp)
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at this
  exact norm_eq_zero.1 (ST.eq_zero_of_integral μ c.norm (fun _ => norm_nonneg _) this x)

variable [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ]
instance : DiscreteTopology (Cmp Γ) := QuotientGroup.discreteTopology (GaussianFoundations.Lie.isOpen_component Γ)
instance : Fintype (Cmp Γ) := .ofFinite _
instance instFiniteIndexConnectedComponentOfOne : (connectedComponentOfOne Γ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
theorem isOpen_component (x : Γ) : IsOpen (connectedComponent x) := by
  rw [← preimage_component (Homeomorph.mulLeft x⁻¹), Homeomorph.isOpen_preimage]; simpa [connectedComponentOfOne] using GaussianFoundations.Lie.isOpen_component Γ
theorem continuous_of_component {X : Type*} [TopologicalSpace X] {F : Γ → X} (h : ∀ x y : Γ, (x : Cmp Γ) = y → F x = F y) : Continuous F := by
  rw [show F = (fun c : Cmp Γ => F c.out) ∘ (↑) from funext fun x => h _ _ (by simp)]
  exact continuous_of_discreteTopology.comp QuotientGroup.continuous_mk

variable [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : Γ → E}

theorem preserving_conj (x : Γ) : MeasurePreserving (fun y => x * y * x⁻¹) μ μ :=
  have := GaussianFoundations.Lie.IsLie.secondCountable Γ
  (MulAut.conj x).toMonoidHom.measurePreserving (show Continuous fun y => x * y * x⁻¹ by fun_prop) (MulAut.conj x).surjective rfl
instance right_invariant : μ.IsMulRightInvariant :=
  ⟨fun x => by simpa [Function.comp_def] using ((preserving_conj μ x⁻¹).comp (measurePreserving_mul_left μ x)).map_eq⟩

def avg (F : Γ → E) (x : Γ) : E := ⨍ y in connectedComponent x, F y ∂μ

theorem measure_component (x : Γ) : μ.real (connectedComponent x) = (Nat.card (Cmp Γ) : ℝ)⁻¹ := by
  have := Subgroup.index_mul_measure _ (GaussianFoundations.Lie.isOpen_component Γ).measurableSet μ
  rw [← preimage_component (Homeomorph.mulLeft x⁻¹), Measure.real, Homeomorph.coe_mulLeft, measure_preimage_mul]
  simp only [inv_mul_cancel]
  rw [measure_univ] at this
  exact eq_inv_of_mul_eq_one_right (ENNReal.toReal_mul.symm.trans congr(($this).toReal))
theorem avg_eq (x : Γ) : avg μ F x = (Nat.card (Cmp Γ) : ℝ) • ∫ y in connectedComponent x, F y ∂μ := by rw [avg, setAverage_eq, measure_component, inv_inv]
theorem avg_congr {x y : Γ} (h : (x : Cmp Γ) = y) : avg μ F x = avg μ F y := by rw [avg, component_congr h, avg]
theorem continuous_avg : Continuous (avg μ F) := continuous_of_component fun _ _ => avg_congr μ
theorem avg_comp (e : Γ ≃ₜ Γ) (p : MeasurePreserving e μ μ) (x : Γ) : avg μ (fun y => F (e y)) x = avg μ F (e x) := by
  rw [avg_eq, avg_eq, ← preimage_component e, p.setIntegral_preimage_emb e.measurableEmbedding]
theorem avg_mul_left (g x : Γ) : avg μ (fun y => F (g * y)) x = avg μ F (g * x) := avg_comp μ (.mulLeft g) (measurePreserving_mul_left μ g) x
theorem avg_mul_right (g x : Γ) : avg μ (fun y => F (y * g)) x = avg μ F (x * g) := avg_comp μ (.mulRight g) (measurePreserving_mul_right μ g) x
theorem avg_eq' (x : Γ) : avg μ F x = (Nat.card (Cmp Γ) : ℝ) • ∫ y in connectedComponentOfOne Γ, F (x * y) ∂μ := by
  have := (avg_mul_left μ (F := F) x 1).symm.trans (avg_eq μ 1)
  rwa [mul_one] at this
theorem IsClassFun.avg {F : Γ → ℂ} (h : IsClassFun F) : IsClassFun (avg μ F) := fun x y => by
  rw [← avg_mul_right, ← avg_mul_left]; simp only [h x]
theorem avg_congr_fun {G : Γ → E} {x : Γ} (h : ∀ y ∈ connectedComponent x, F y = G y) : avg μ F x = avg μ G x := by
  rw [avg_eq, avg_eq, setIntegral_congr_fun (isOpen_component x).measurableSet h]
theorem avg_of_const {x : Γ} {c : E} (h : ∀ y ∈ connectedComponent x, F y = c) : avg μ F x = c := by
  rw [avg_congr_fun μ h, avg_eq, setIntegral_const, measure_component, smul_inv_smul₀ (by exact_mod_cast Nat.card_pos.ne')]
theorem integrable (c : Continuous F) : Integrable F μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
theorem sum_avg (c : Continuous F) : ∑ q : Cmp Γ, avg μ F q.out = (Nat.card (Cmp Γ) : ℝ) • ∫ y, F y ∂μ := by
  simp only [avg_eq, ← Finset.smul_sum]
  rw [← integral_iUnion_fintype (fun _ => (isOpen_component _).measurableSet) _ fun _ => (integrable μ c).integrableOn,
    Set.eq_univ_of_forall (s := ⋃ q : Cmp Γ, connectedComponent q.out) fun x => Set.mem_iUnion.2 ⟨x, mem_component'.2 (by simp)⟩, setIntegral_univ]
  exact fun a b ne => Set.disjoint_left.2 fun x h k => ne (by simpa using (mem_component'.1 h).symm.trans (mem_component'.1 k))
theorem avg_avg (x : Γ) : avg μ (avg μ F) x = avg μ F x := avg_of_const μ fun _ h => avg_congr μ (mem_component'.1 h)
theorem integral_avg (c : Continuous F) : ∫ y, avg μ F y ∂μ = ∫ y, F y ∂μ := by
  apply smul_right_injective E (show (Nat.card (Cmp Γ) : ℝ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  simp only [← sum_avg μ c, ← sum_avg μ (continuous_avg μ), avg_avg]
theorem avg_map {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] (L : E →L[ℝ] E') (c : Continuous F) (x : Γ) : avg μ (fun y => L (F y)) x = L (avg μ F x) := by
  rw [avg_eq, avg_eq, L.integral_comp_comm (integrable μ c).integrableOn, map_smul]
theorem avg_add {G : Γ → E} (c : Continuous F) (c' : Continuous G) (x : Γ) : avg μ (F + G) x = avg μ F x + avg μ G x := by
  simp only [avg_eq, ← smul_add, ← integral_add' (integrable μ c).integrableOn (integrable μ c').integrableOn]
theorem avg_pos {F : Γ → ℝ} (c : Continuous F) (p : ∀ y, 0 ≤ F y) {x y : Γ} (h : y ∈ connectedComponent x) (ne : F y ≠ 0) : 0 < avg μ F x := by
  rw [avg_eq]
  refine smul_pos (by exact_mod_cast Nat.card_pos) ((setIntegral_pos_iff_support_of_nonneg_ae (.of_forall p) (integrable μ c).integrableOn).2 ?_)
  exact (c.isOpen_support.inter (isOpen_component x)).measure_pos μ ⟨y, ne, h⟩
theorem avg_of_mean {F : Γ → ℂ} (c : Continuous F) {m : ℂ} (h : Mean (fun y : connectedComponentOfOne Γ => F y) m) : avg μ F 1 = m := by
  obtain ⟨ι, s, a, g, one, h⟩ := h
  rw [← avg_of_const μ (F := fun y => ∑ i ∈ s, a i * F (g i * y)) (x := 1) (c := m) fun y k => by simpa using h 1 ⟨y, k⟩, avg_eq μ (F := fun y => ∑ i ∈ s, _),
    integral_finset_sum _ fun i _ => (integrable μ (by fun_prop)).integrableOn, Finset.smul_sum, ← one_mul (avg μ F 1), ← one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ← mul_smul_comm, ← avg_eq, avg_mul_left, avg_congr μ (x := g i * 1) (y := 1) (by simp)]

open scoped Matrix.Norms.Elementwise in
theorem isChar_avg {d : ℕ} {f : Γ → ℂ} (h : IsChar d f) : ∃ e, IsChar e (avg μ f) := by
  refine Automorphic.Curve.char_induction (P := fun _ f => ∃ e, IsChar e (avg μ f)) h ⟨0, (Automorphic.isChar_const 0).of_eq rfl fun x => (avg_of_const μ (by simp)).symm⟩
    (fun a b ⟨_, k⟩ ⟨_, l⟩ => ⟨_, (k.add l).of_eq rfl fun x => (avg_add μ a.continuous b.continuous x).symm⟩) fun {d} ρ c u s => ?_
  have l (g : Γ) : ρ g * avg μ ρ 1 = avg μ ρ g := by
    simpa [← map_mul, avg_mul_left] using show ρ g * _ = avg μ (ρ g * ρ ·) 1 from (avg_map μ (LinearMap.mulLeft ℝ (ρ g)).toContinuousLinearMap c 1).symm
  have r (g : Γ) : avg μ ρ 1 * ρ g = avg μ ρ g := by
    simpa [← map_mul, avg_mul_right] using show _ * ρ g = avg μ (ρ · * ρ g) 1 from (avg_map μ (LinearMap.mulRight ℝ (ρ g)).toContinuousLinearMap c 1).symm
  obtain ⟨a, e⟩ := s (avg μ ρ 1) fun g => (r g).trans (l g).symm
  by_cases z : a = 0
  · refine ⟨0, (Automorphic.isChar_const 0).of_eq rfl fun x => ?_⟩
    simpa [← l x, e, z] using show trace _ = avg μ (fun g => (ρ g).trace) x from (avg_map μ (traceLinearMap _ ℝ ℂ).toContinuousLinearMap c x).symm
  · refine ⟨d + 1, ρ, c, fun g => mem_unitaryGroup_iff.2 (by rw [← u, ← map_mul, mul_inv_cancel, map_one]), fun x => (avg_of_const μ fun y k => ?_).symm⟩
    have := avg_congr μ (F := ρ) (mem_component'.1 k)
    rw [← l, ← l x, e, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at this
    rw [smul_right_injective _ z this]

end GeneralLinearForms.Link.SatoTateComponents
