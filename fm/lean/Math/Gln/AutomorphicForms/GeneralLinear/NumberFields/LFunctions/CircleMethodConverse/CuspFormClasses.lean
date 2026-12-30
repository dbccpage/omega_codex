import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal NNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

namespace CuspClassStability
open LocalHaarMeasure
variable {α : Place E → Fin r → ℂ} {f f' : GA r E → ℂ} {v : Place E}

theorem step_left {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {y : G → ℂ} (hy : IsStep y) :
    ∀ᶠ κ in 𝓝 (1 : G), ∀ x, y (κ * x) = y x := by
  have h : ∀ᶠ κ in 𝓝 (1 : G), ∀ x ∈ tsupport y, y (κ * x) = y x ∧ y (κ⁻¹ * x) = y x := by
    refine hy.compact.isCompact.eventually_forall_of_forall_eventually fun x _ => ?_
    have h0 := (hy.constant.comp_continuous (continuous_snd : Continuous fun z : G × G => z.2)).eventually_eq (1, x)
    have h1 := (hy.constant.comp_continuous (by fun_prop : Continuous fun z : G × G => z.1 * z.2)).eventually_eq (1, x)
    have h2 := (hy.constant.comp_continuous (by fun_prop : Continuous fun z : G × G => z.1⁻¹ * z.2)).eventually_eq (1, x)
    filter_upwards [h0, h1, h2] with z a b c
    simp only [Function.comp, one_mul, inv_one] at a b c
    exact ⟨b.trans a.symm, c.trans a.symm⟩
  filter_upwards [h] with κ hκ x
  by_cases h1 : x ∈ tsupport y
  · exact (hκ x h1).1
  by_cases h2 : κ * x ∈ tsupport y
  · simpa using (hκ _ h2).2.symm
  rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]

theorem matrixAt_mem_unitsOff {T : Finset (Place E)} (hv : v ∈ T) (x : GL (Fin r) (Loc v)) : matrixAt v x ∈ unitsOff r T :=
  mem_unitsOff.2 fun p hp => by
    rw [comp_matrixAt_ne (fun e : p = v => hp (e ▸ hv))]; exact one_mem _

theorem archGL_mem (T : Finset (Place E)) (y) : (Spectrum.archGL y : GA r E) ∈ unitsOff r T :=
  mem_unitsOff.2 fun p _ => by rw [Spectrum.comp_archGL]; exact one_mem _

theorem near_one {k : GL (Fin r) (Loc v)} (hk : k ∈ maximalCompact r v) : Spectrum.Near 1 k := fun i j => by
  rw [Nat.cast_one, norm_one, ← Spectrum.integral_sub_one]
  exact (Bounded.mem_maximalCompact.1 hk i j).1

theorem fin_mem {x : GA r E} (hx : x ∈ unitsOff r ∅) : (Spectrum.archGL (compArch x))⁻¹ * x ∈ Spectrum.principal r 1 E := by
  refine Spectrum.mem_principal.2 ⟨by simp [Spectrum.compArch_archGL], fun v => ?_⟩
  have := mem_unitsOff.1 hx v (by simp)
  rw [map_mul, map_inv, Spectrum.comp_archGL, inv_one, one_mul]
  exact ⟨near_one this, near_one (inv_mem this)⟩

theorem continuous_realMat : Continuous fun x : GA r E => realMat x.1 :=
  continuous_pi fun p => continuous_arch.comp (Units.continuous_val.matrix_elem p.1 p.2)

theorem exists_compact {φ : RealMat r r E → ℂ} (hφ : Bump φ) :
    ∃ C : Set (GA r E), IsCompact C ∧ ∀ x ∈ unitsOff r ∅, φ (realMat x.1) ≠ 0 → x ∈ C := by
  have he : IsEmbedding (Units.val : GL (Fin r) (mixedEmbedding.mixedSpace E) → _) :=
    Units.isEmbedding_val_mk' (f := fun x => x⁻¹)
      (fun x hx => (continuousAt_matrix_inv x (by
        obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).1 hx
        rw [← hu]
        exact NormedRing.inverse_continuousAt u)).continuousWithinAt)
      (fun u => (Matrix.coe_units_inv u).symm)
  have hc : Continuous fun x : RealMat r r E => (of x.curry : Matrix _ _ _) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  have hK := he.isInducing.isCompact_preimage' (hφ.2.1.isCompact.image hc) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hφ.2.2 x hx).unit, rfl⟩)
  refine ⟨_, (hK.image Spectrum.continuous_archGL).mul (Spectrum.isCompact_principal (N := 1)), fun x hx h => ?_⟩
  exact ⟨_, ⟨compArch x, ⟨realMat x.1, subset_tsupport _ h, rfl⟩, rfl⟩, _, fin_mem hx, mul_inv_cancel_left _ _⟩

theorem integrable_inf {φ : RealMat r r E → ℂ} (hφ : Bump φ) (s : ℂ) :
    IntegrableOn (fun x : GA r E => φ (realMat x.1) * power s x) ((unitsOff r ∅ : Subgroup (GA r E)) : Set (GA r E)) .haar := by
  obtain ⟨C, hC, h⟩ := exists_compact hφ
  have hc : Continuous fun x : GA r E => φ (realMat x.1) * power s x :=
    (hφ.1.continuous.comp continuous_realMat).mul (Grand.Edge.continuous_power s)
  refine (hc.continuousOn.integrableOn_compact hC).of_forall_sdiff_eq_zero isOpen_unitsOff.measurableSet fun x hx => ?_
  have : φ (realMat x.1) = 0 := by
    by_contra h0
    exact hx.2 (h x hx.1 h0)
  simp [this]

theorem power_principal {m : ℕ} {κ : GA r E} (hκ : κ ∈ Spectrum.principal r m E) (s : ℂ) : power s κ = 1 := by
  have h1 : arch κ.1.det = 1 := by
    have : (compArch κ).1.det = 1 := by rw [(Spectrum.mem_principal.1 hκ).1]; simp
    rw [← this, RingHom.map_det]; rfl
  have h2 : ∀ v, ‖ev v κ.1.det‖ = 1 := fun v => (Grand.Jacquet.mem_compact_iff.1 (Spectrum.comp_mem hκ v)).2
  rw [Grand.Jacquet.power_eq, detNorm_apply, inorm_eq, GeneralLinearGroup.val_det_apply, h1]
  simp [h2]

theorem form_lin {T : Finset (Place E)} (c : ℂ) (h : IsForm T α f) (h' : IsForm T α f') : IsForm T α (c • f + f') :=
  (h.const_mul c).add h'

theorem lin (c : ℂ) (h : InClass α f) (h' : InClass α f') : InClass α (c • f + f') := by
  obtain ⟨⟨S, hS⟩, m, hm, h⟩ := h
  obtain ⟨⟨S', hS'⟩, m', hm', h'⟩ := h'
  refine ⟨⟨S ∪ S', form_lin c (hS.mono Finset.subset_union_left) (hS'.mono Finset.subset_union_right)⟩, m * m', mul_ne_zero hm hm',
    fun κ hκ g => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, h κ (Spectrum.principal_le (dvd_mul_right _ _) hκ),
    h' κ (Spectrum.principal_le (dvd_mul_left _ _) hκ)]

theorem act_class {k : GA r E → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    (hl : ∃ m ≠ 0, ∀ κ ∈ Spectrum.principal r m E, ∀ x, k (κ * x) = k x) (h : InClass α f) : InClass α (act k f) := by
  obtain ⟨⟨S, hS⟩, -⟩ := h
  obtain ⟨m, hm, hl⟩ := hl
  obtain ⟨T, hT, hT'⟩ := ((eventually_subset_unitsOff hc.isCompact).and (eventually_ge_atTop S)).exists
  refine ⟨⟨T, (hS.mono hT').integral (hk.integrable_of_hasCompactSupport hc) measurable_id
    (Eventually.of_forall fun x hx => hT (subset_tsupport _ hx))⟩, m, hm, fun κ hκ g => ?_⟩
  unfold act
  rw [← integral_mul_left_eq_self (fun x => k x * f (g * x)) κ]
  simp only [hl κ hκ, mul_assoc]

theorem form_inf {φ : RealMat r r E → ℂ} (hφ : Bump φ) (s : ℂ) {T : Finset (Place E)} (h : IsForm T α f) : IsForm T α (zInf φ s f) :=
  h.integral (integrable_inf hφ _) (Spectrum.continuous_archGL.comp continuous_compArch).measurable
    (Eventually.of_forall fun _ _ => archGL_mem _ _)

theorem inf_class {φ : RealMat r r E → ℂ} (hφ : Bump φ) (s : ℂ) (h : InClass α f) : InClass α (zInf φ s f) := by
  obtain ⟨⟨S, hS⟩, m, hm, h⟩ := h
  refine ⟨⟨S, form_inf hφ s hS⟩, m, hm, fun κ hκ g => ?_⟩
  unfold zInf
  congr 1
  funext x
  rw [mul_assoc g, ← (Spectrum.commute_archGL (Spectrum.mem_principal.1 hκ).1 _).eq, ← mul_assoc g, h κ hκ]

theorem form_loc' {y : GL (Fin r) (Loc v) → ℂ} (hy : Integrable y (muAt r v)) {T : Finset (Place E)} (hv : v ∈ T) (h : IsForm T α f) :
    IsForm T α fun g => intAt fun x => y x * f (g * matrixAt v x) := by
  simp only [int]
  exact h.integral hy continuous_matrixAt.measurable (Eventually.of_forall fun x _ => matrixAt_mem_unitsOff hv x)

theorem step_integrable {y : GL (Fin r) (Loc v) → ℂ} (hy : IsStep y) : Integrable y (muAt r v) :=
  hy.constant.continuous.integrable_of_hasCompactSupport hy.compact

theorem loc_class' {y : GL (Fin r) (Loc v) → ℂ} (hy : Integrable y (muAt r v)) (hl : ∀ᶠ κ in 𝓝 1, ∀ x, y (κ * x) = y x)
    (h : InClass α f) : InClass α fun g => intAt fun x => y x * f (g * matrixAt v x) := by
  obtain ⟨⟨S, hS⟩, m, hm, h⟩ := h
  have hl' : ∀ᶠ κ : GA r E in 𝓝 1, ∀ x, y (comp v κ * x) = y x := by
    rw [← map_one (comp (n := r) v)] at hl
    exact continuous_comp.continuousAt.eventually hl
  obtain ⟨m', hm', h'⟩ := Spectrum.exists_principal_subset hl'
  refine ⟨⟨insert v S, form_loc' hy (Finset.mem_insert_self _ _) (hS.mono (Finset.subset_insert _ _))⟩, m * m', mul_ne_zero hm hm',
    fun κ hκ g => ?_⟩
  have h1 := Spectrum.principal_le (dvd_mul_right _ _) hκ
  have h2 := h' (Spectrum.principal_le (dvd_mul_left _ _) hκ)
  have h3 : (matrixAt v (comp v κ))⁻¹ * κ ∈ Spectrum.principal r m E :=
    mul_mem (inv_mem (Spectrum.matrixAt_mem ((Spectrum.mem_principal.1 h1).2 v))) h1
  have h4 : comp v ((matrixAt v (comp v κ))⁻¹ * κ) = 1 := by rw [map_mul, map_inv, comp_matrixAt, inv_mul_cancel]
  simp only [int]
  rw [← integral_mul_left_eq_self (fun x => y x * f (g * matrixAt v x)) (comp v κ)]
  congr 1
  funext x
  rw [h2 x, ← h _ h3 (g * matrixAt v (_ * _)), map_mul, mul_assoc g, mul_assoc g, mul_assoc, ← (commute_matrixAt h4 x).eq,
    mul_assoc _ κ, mul_inv_cancel_left]

theorem twist {s : ℂ} (hs : s.re = 0) (h : InClass α f) : InClass (fun v i => placeNormNegPow v s * α v i) fun g => power s g * f g := by
  obtain ⟨⟨S, ⟨h1, ⟨C, h2⟩, h3, h4⟩, hS⟩, m, hm, h⟩ := h
  refine ⟨⟨S, IsForm.of_hecke ⟨(Grand.Edge.continuous_power s).mul h1, ⟨C, fun g => ?_⟩, fun γ g => ?_, fun k a b g => ?_⟩
    (fun p hp k hk g => ?_) fun p hp j g => ?_⟩, m, hm, fun κ hκ g => ?_⟩
  · simpa [Grand.Edge.norm_power, hs] using h2 g
  · rw [Grand.Jacquet.power_mul, Grand.Jacquet.power_global, one_mul, h3]
  · have : ∀ x, power s (unipotent k x * g) = power s g := fun x => by
      simp only [power, detPos_mul, Grand.Edge.detPos_unipotent, zero_add]
    simp only [this]
    rw [integral_const_mul, h4 k a b, mul_zero]
  · rw [Grand.Jacquet.power_mul, Grand.Jacquet.power_matrixAt hk, mul_one, (hS p hp).1 k hk]
  · have := (Grand.Jacquet.satake_power (hS p hp) s 1 g).2 j 1
    simp only [one_mul, map_one, mul_one] at this
    exact this
  · simp only [Grand.Jacquet.power_mul, power_principal hκ, mul_one, h κ hκ]

end CuspClassStability
open CuspClassStability

theorem s_class : St_class E where
  zero _ _ T := ⟨⟨⟨T, IsForm.zero⟩, 1, one_ne_zero, fun _ _ _ => rfl⟩, IsForm.zero⟩
  lin _ _ c _ _ := ⟨lin c, fun _ => form_lin c⟩
  act _ _ _ _ := act_class
  inf _ _ _ s _ hφ h := ⟨inf_class hφ s h, fun _ => form_inf hφ s⟩
  loc _ _ _ _ _ hy h := ⟨loc_class' (step_integrable hy) (step_left hy) h, fun _ => form_loc' (step_integrable hy)⟩
  twist _ _ _ _ := twist

end GeneralLinearForms.Arcs
