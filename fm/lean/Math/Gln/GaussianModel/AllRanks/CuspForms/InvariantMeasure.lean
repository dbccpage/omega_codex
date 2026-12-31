import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : GA n E → V} {f : GA n E → ℂ}

instance sFinite_vol : SFinite (vol n E) := inferInstanceAs (SFinite (Measure.restrict ..))

theorem map_involution {e : GA n E → GA n E} (m : Measurable e) (i : e.Involutive) (_ : (Measure.haar.map e).IsMulLeftInvariant)
    (_ : IsFiniteMeasureOnCompacts (Measure.haar.map e)) : Measure.haar.map e = .haar := by
  obtain ⟨c, h⟩ : ∃ c : ℝ≥0, Measure.haar.map e = c • .haar := ⟨_, Measure.isMulLeftInvariant_eq_smul ..⟩
  obtain ⟨K, k, near⟩ := exists_compact_mem_nhds (1 : GA n E)
  have := congr(($h).map e K)
  rw [Measure.map_map m m, i.comp_self, Measure.map_id, Measure.map_smul _ m.aemeasurable, h, smul_smul, Measure.coe_nnreal_smul_apply, eq_comm,
    ENNReal.mul_eq_right (Measure.measure_pos_of_mem_nhds _ near).ne' k.measure_ne_top, ENNReal.coe_eq_one, ← sq, pow_eq_one_iff] at this
  simp [h, this.resolve_right two_ne_zero]

instance isInvInvariant_haar : (Measure.haar : Measure (GA n E)).IsInvInvariant :=
  ⟨map_involution continuous_inv.measurable inv_inv (inferInstanceAs Measure.haar.inv.IsMulLeftInvariant)
    (inferInstanceAs (IsFiniteMeasureOnCompacts Measure.haar.inv))⟩

def dualEquiv : GA n E ≃ₜ* GA n E := ⟨⟨⟨dual, dual, dual_dual, dual_dual⟩, map_mul _⟩, continuous_dual, continuous_dual⟩

theorem embedding_dual : MeasurableEmbedding (dual : GA n E → _) := dualEquiv.toHomeomorph.measurableEmbedding

theorem preserving_dual : MeasurePreserving dual (.haar : Measure (GA n E)) .haar :=
  have := (dualEquiv (n := n) (E := E)).isHaarMeasure_map .haar
  ⟨embedding_dual.measurable, map_involution embedding_dual.measurable dual_dual this.2 this.1⟩

theorem integral_dual (u : GA n E → V) : ∫ g, u (dual g) ∂.haar = ∫ g, u g ∂.haar := preserving_dual.integral_comp embedding_dual u

theorem fundamental_dual : IsFundamentalDomain (Series.rationals n E) (dual ⁻¹' region n E) .haar := by
  refine .mk' (embedding_dual.measurable measurableSet_region).nullMeasurableSet fun g => ?_
  obtain ⟨γ, m, u⟩ := existsUnique_region (dual g)
  simp only [Set.mem_preimage, Subgroup.smul_def, smul_eq_mul, map_mul]
  refine ⟨⟨_, dual γ, rfl⟩, m, ?_⟩
  rintro ⟨_, δ, rfl⟩ m
  obtain rfl := u (dual δ) m
  rfl

theorem lintegral_vol_dual {u : GA n E → ℝ≥0∞} (left : ∀ γ g, u (global γ * g) = u g) : ∫⁻ g, u (dual g) ∂vol n E = ∫⁻ g, u g ∂vol n E :=
  (isFundamentalDomain_region.setLIntegral_eq fundamental_dual _ (by rintro ⟨_, γ, rfl⟩ g; exact (congrArg u (map_mul ..)).trans (left (dual γ) _))).trans
    (preserving_dual.setLIntegral_comp_preimage_emb embedding_dual u _)

theorem integral_vol_dual (left : ∀ γ g, u (global γ * g) = u g) : ∫ g, u (dual g) ∂vol n E = ∫ g, u g ∂vol n E :=
  (isFundamentalDomain_region.setIntegral_eq fundamental_dual (by rintro ⟨_, γ, rfl⟩ g; exact (congrArg u (map_mul ..)).trans (left (dual γ) _))).trans
    (preserving_dual.setIntegral_preimage_emb embedding_dual u _)

theorem mean_eq (f : GA n E → ℂ) : mean f = ∫ g, (Set.Ioc 0 1).indicator 1 (detPos g) * f g ∂vol n E := by
  rw [mean, ← integral_indicator (continuous_detPos.measurable measurableSet_Ioc)]
  simp only [Set.indicator, Set.mem_preimage, ite_mul, Pi.one_apply, one_mul, zero_mul]

theorem integrable_unit : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℂ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))

theorem integral_unit : ∫ t, (Set.Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℂ) t = 1 := by simp [integral_indicator]

variable [NeZero n]

theorem exists_scale (t : ℝ) : ∃ s, ∀ g : GA n E, detPos (g * scale s) = detPos g + t :=
  ⟨-t / (n * Module.finrank ℚ E), fun g => by have := NeZero.ne n; have := degree_ne_zero E; simp; field_simp⟩

variable (n E) in
theorem map_detPos : ∃ c : NNReal, c ≠ 0 ∧ (vol n E).map detPos = c • volume := by
  have m := (continuous_detPos (n := n) (E := E)).measurable
  have : ((vol n E).map detPos).IsAddLeftInvariant := ⟨fun t => Measure.ext_of_lintegral _ fun f c => by
    obtain ⟨s, e⟩ := exists_scale (n := n) (E := E) t
    rw [lintegral_map c (measurable_const_add t), lintegral_map (by fun_prop) m, lintegral_map c m]
    simpa only [e, add_comm] using lintegral_vol_mul (f := fun g : GA n E => f (detPos g)) (by simp) (scale s)⟩
  have : IsFiniteMeasureOnCompacts ((vol n E).map detPos) := ⟨fun K k => by
    obtain ⟨T, b⟩ := k.isBounded.exists_norm_le
    rw [Measure.map_apply m k.measurableSet]
    exact (measure_mono fun g => b (detPos g)).trans_lt (vol_slab_lt_top T)⟩
  obtain ⟨c, e⟩ : ∃ c : ℝ≥0, (vol n E).map detPos = c • volume := ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩
  refine ⟨c, fun z => ?_, e⟩
  rw [z, zero_smul, Measure.map_eq_zero_iff m.aemeasurable, vol, Measure.restrict_eq_zero] at e
  exact isFundamentalDomain_region.measure_ne_zero (NeZero.ne _) e

theorem integrable_detPos {χ : ℝ → V} (i : Integrable χ) : Integrable (fun g => χ (detPos g)) (vol n E) := by
  obtain ⟨c, -, e⟩ := map_detPos n E
  exact Integrable.comp_measurable (e ▸ i.smul_measure_nnreal) continuous_detPos.measurable

theorem integral_detPos {χ : ℝ → ℂ} (i : Integrable χ) (c : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) (left : ∀ γ g, f (global γ * g) = f g)
    (central : ∀ t g, f (scale t * g) = f g) : ∫ g, χ (detPos g) * f g ∂vol n E = (∫ t, χ t) * mean f := by
  obtain ⟨C, b⟩ := b
  have swap {χ ψ : ℝ → ℂ} (i : Integrable χ) (j : Integrable ψ) :
      (∫ t, ψ t) * ∫ g, χ (detPos g) * f g ∂vol n E = ∫ t, ∫ g, χ (detPos g) * f g * ψ (detPos g + t) ∂vol n E := by
    have := ((MeasurePreserving.id (vol n E)).skew_product (g := fun g t => detPos g + t) (continuous_detPos.measurable.comp measurable_fst |>.add measurable_snd)
      (.of_forall fun _ => map_add_left_eq_self volume _)).integrable_comp_of_integrable
      (((integrable_detPos i).mul_bdd c.aestronglyMeasurable (.of_forall b)).mul_prod j)
    rw [← integral_integral_swap (f := fun g t => χ (detPos g) * f g * ψ (detPos g + t)) this, mul_comm]
    simp only [integral_const_mul, integral_add_left_eq_self, integral_mul_const]
  rw [← one_mul (∫ g, _ ∂vol n E), ← integral_unit, mean_eq, swap i integrable_unit, swap integrable_unit i, ← integral_neg_eq_self]
  refine congrArg _ (funext fun t => ?_)
  obtain ⟨s, e⟩ := exists_scale (n := n) (E := E) t
  rw [← integral_vol_mul (by simp [left]) (scale s)]
  refine congrArg _ (funext fun g => ?_)
  rw [e, ← commute_scale, central, add_neg_cancel_right]; ring

theorem mean_mul_right (c : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) (left : ∀ γ g, f (global γ * g) = f g)
    (central : ∀ t g, f (scale t * g) = f g) (h : GA n E) : mean (fun g => f (g * h)) = mean f := by
  have := integral_detPos (integrable_unit.comp_sub_right (detPos h)) c b left central
  rw [integral_sub_right_eq_self, integral_unit, one_mul, ← integral_vol_mul (by simp [left]) h] at this
  simpa only [mean_eq, detPos_mul, add_sub_cancel_right] using this

theorem mean_dual (c : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) (left : ∀ γ g, f (global γ * g) = f g)
    (central : ∀ t g, f (scale t * g) = f g) : mean (fun g => f (dual g)) = mean f := by
  have := integral_detPos integrable_unit.comp_neg c b left central
  rw [integral_neg_eq_self, integral_unit, one_mul, ← integral_vol_dual (by simp [left])] at this
  simpa only [mean_eq, detPos_dual, neg_neg] using this

theorem mean_mul_conj_ne_zero (c : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) (left : ∀ γ g, f (global γ * g) = f g)
    (central : ∀ t g, ‖f (scale t * g)‖ = ‖f g‖) (ne : f ≠ 0) : mean (fun g => f g * conj (f g)) ≠ 0 := fun z => by
  obtain ⟨C, b⟩ := b
  have b (g) : ‖‖f g‖ ^ 2‖ ≤ C ^ 2 := by rw [norm_pow, norm_norm]; grw [b]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow] at z
  have := integral_detPos (χ := fun t => ((1 + t ^ 2)⁻¹ : ℝ)) (f := fun g => (‖f g‖ ^ 2 : ℝ)) integrable_inv_one_add_sq.ofReal (by fun_prop)
    ⟨_, fun g => (Complex.norm_real _).trans_le (b g)⟩ (by simp [left]) (by simp [central])
  simp only [z, mul_zero, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_eq_zero] at this
  rw [integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
    ((integrable_detPos integrable_inv_one_add_sq).mul_bdd (c.norm.fun_pow 2).aestronglyMeasurable (.of_forall b))] at this
  have : ∀ᵐ g ∂vol n E, f g = 0 := this.mono fun g e => by simpa using (mul_eq_zero.1 e).resolve_left (by positivity)
  refine ne ((c.ae_eq_iff_eq .haar continuous_const).1 (isFundamentalDomain_region.measure_zero_of_invariant _ ?_
    ((Measure.restrict_apply' measurableSet_region).symm.trans this)))
  rintro ⟨_, γ, rfl⟩
  ext g
  exact Set.mem_smul_set_iff_inv_smul_mem.trans (Iff.of_eq congr($(left γ⁻¹ g) ≠ 0))

end Grand.Cusp
