import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.IndicatorIntegral
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Metric SymplecticTransfer Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
variable {x y : LocalCorrespondence.LF}
local instance instBorelSpaceK_artinConjecture_5 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceK_artinConjecture_6 : BorelSpace y.K := ⟨rfl⟩
theorem toHom (φ : y.K →+* x.K) (hc : Continuous φ) (hb : Function.Bijective φ) :
    ∃ e : y.K ≃ₜ x.K, ∀ a, e a = φ a := by
  have ho : IsOpenMap φ := φ.toAddMonoidHom.isOpenMap_of_sigmaCompact hb.2 hc
  exact ⟨(Equiv.ofBijective φ hb).toHomeomorphOfContinuousOpen hc ho, fun a => rfl⟩
theorem iso_norm (φ : y.K →+* x.K) (e : y.K ≃ₜ x.K) (he : ∀ a, e a = φ a) (μ : Measure y.K) [μ.IsAddHaarMeasure]
    (a : y.K) : ‖φ a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hφ : φ a ≠ 0 := fun h => ha (φ.injective (h.trans (map_zero φ).symm))
  let ea : y.K ≃+ x.K := { e.toEquiv with map_add' := fun p q => by simp [he] }
  have := ea.isAddHaarMeasure_map μ e.continuous e.symm.continuous
  have h1 := SymplecticTransfer.addHaar_map_mul_left_local (μ.map ea) hφ
  rw [Measure.map_map (measurable_const_mul _) (show Measurable ea from e.continuous.measurable),
    show (φ a * ·) ∘ (ea : y.K → x.K) = (ea : y.K → x.K) ∘ (a * ·) from funext fun b => by
      show φ a * e b = e (a * b); simp [he],
    ← Measure.map_map (show Measurable ea from e.continuous.measurable) (measurable_const_mul _), SymplecticTransfer.addHaar_map_mul_left_local μ ha,
    Measure.map_smul (hf := (show Measurable ea from e.continuous.measurable).aemeasurable)] at h1
  have h2 := congrArg (fun m : Measure x.K => m (closedBall 0 1)) h1
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  have := (ENNReal.mul_left_inj (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne).1 h2
  have h4 := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 this
  exact (inv_injective h4).symm
theorem real_mul (μ : Measure y.K) [μ.IsAddHaarMeasure] {a : y.K} (ha : a ≠ 0) {S : Set y.K} (hS : MeasurableSet S) :
    μ.real ((a * ·) ⁻¹' S) = ‖a‖⁻¹ * μ.real S := by
  rw [measureReal_def, ← Measure.map_apply (measurable_const_mul _) hS, SymplecticTransfer.addHaar_map_mul_left_local μ ha, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem plancherel (φ : y.K →+* x.K) (hφc : Continuous φ) (hb : Function.Bijective φ) (Dx : LocalCorrespondence.Ms x) (Dy : LocalCorrespondence.Ms y)
    (c : x.K) (hψ : ∀ a, Dy.ψ a = Dx.ψ (c * φ a)) :
    ∃ ν : Measure y.K, ν.IsAddHaarMeasure ∧
      (∀ (ι : Type) [Fintype ι] (f : (ι → x.K) → ℂ), (∫ b, f b ∂Measure.pi fun _ =>
          ENNReal.ofReal (‖c‖ ^ (-(1 / 2 : ℝ))) • Dx.dx) = ∫ b, f (fun i => φ (b i)) ∂Measure.pi fun _ => ν) ∧
      ∀ s : y.K, s ≠ 0 → ν.real (closedBall 0 ‖s‖) * Dy.dx.real (Ann (Dx.ψ.compAddMonoidHom φ.toAddMonoidHom) s) = 1 := by
  classical
  have := Dx.haar
  have := Dy.haar
  set χ := Dx.ψ.compAddMonoidHom φ.toAddMonoidHom
  have hχ : Continuous χ := Dx.cont.comp hφc
  have hχe : ∀ a, χ a = Dx.ψ (φ a) := fun a => rfl
  obtain ⟨e, he⟩ := toHom φ hφc hb
  have hn : ∀ a, ‖φ a‖ = ‖a‖ := iso_norm φ e he Dy.dx
  have hc0 : c ≠ 0 := fun h => Dy.ne (DFunLike.ext _ _ fun a => by simp [hψ, h])
  obtain ⟨c0, hc0'⟩ := hb.2 c
  have c00 : c0 ≠ 0 := fun h => hc0 (by rw [← hc0', h, map_zero])
  set l : ℝ := ‖c‖ ^ (-(1 / 2 : ℝ))
  have hl : 0 < l := Real.rpow_pos_of_pos (norm_pos_iff.2 hc0) _
  set μx : Measure x.K := ENNReal.ofReal l • Dx.dx
  have : μx.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul _ (by simpa using hl) ENNReal.ofReal_ne_top
  have hee : ∀ a, φ (e.symm a) = a := fun a => by rw [← he, e.apply_symm_apply]
  let es : x.K ≃+ y.K := { e.symm.toEquiv with map_add' := fun p q => hb.1 (by show φ (e.symm (p + q)) = φ (e.symm p + e.symm q); rw [map_add φ, hee, hee, hee]) }
  set ν : Measure y.K := μx.map es
  have hνh : ν.IsAddHaarMeasure := es.isAddHaarMeasure_map μx e.symm.continuous e.continuous
  refine ⟨ν, hνh, fun ι _ f => ?_, fun s hs => ?_⟩
  · have hmp : MeasurePreserving (fun (b : ι → x.K) i => es (b i)) (Measure.pi fun _ => μx) (Measure.pi fun _ => ν) :=
      measurePreserving_pi _ _ fun _ => ⟨e.symm.continuous.measurable, rfl⟩
    rw [← hmp.integral_comp ((MeasurableEquiv.piCongrRight fun _ : ι => e.symm.toMeasurableEquiv).measurableEmbedding)]
    congr 1; funext b; congr 1; funext i
    show b i = φ (e.symm (b i))
    rw [← he, e.apply_symm_apply]
  · obtain ⟨κ, -, hκ⟩ := addHaar_eq_smul ν Dy.dx
    have hνS : ∀ S, ν.real S = κ * Dy.dx.real S := fun S => by
      rw [hκ, measureReal_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]; rfl
    set O := closedBall (0 : y.K) 1
    have hball : ν.real (closedBall 0 ‖s‖) = ‖s‖ * ν.real O := by
      rw [show closedBall (0 : y.K) ‖s‖ = (s⁻¹ * ·) ⁻¹' O by
        ext b; simp [O, norm_mul, inv_mul_le_iff₀ (norm_pos_iff.2 hs)], real_mul ν (inv_ne_zero hs) measurableSet_closedBall,
        norm_inv, inv_inv]
    have hAnn : Dy.dx.real (Ann χ s) = ‖s‖⁻¹ * Dy.dx.real (Ann χ 1) := by
      rw [show Ann χ s = (s * ·) ⁻¹' Ann χ 1 from ?_, real_mul _ hs (Ann_closed hχ 1).measurableSet]
      ext a; simp only [Ann, Set.mem_preimage, Set.mem_setOf_eq, norm_one]
      refine ⟨fun h b hb => ?_, fun h b hb => ?_⟩
      · rw [mul_comm s a, mul_assoc]; exact h _ (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hb)
      · have := h (s⁻¹ * b) (by rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hs), mul_one]; exact hb)
        rwa [show s * a * (s⁻¹ * b) = a * b by field_simp] at this
    have hx : ν.real O * ν.real (Ann χ 1) = l ^ 2 := by
      have h1 := congrArg ENNReal.toReal Dx.self
      have eO : es ⁻¹' O = {a : x.K | ‖a‖ ≤ 1} := by
        ext a; show e.symm a ∈ O ↔ _
        simp [O, ← hn (e.symm a), ← he]
      have eA : es ⁻¹' Ann χ 1 = {b : x.K | ∀ a, ‖a‖ ≤ 1 → Dx.ψ (a * b) = 1} := by
        ext b; show e.symm b ∈ Ann χ 1 ↔ _
        simp only [Ann, Set.mem_setOf_eq, hχe, map_mul, norm_one, hee]
        refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
        · have := h (e.symm a) (by rw [← hn, hee]; exact ha)
          rwa [hee, mul_comm] at this
        · rw [mul_comm]; exact h _ (by rw [hn]; exact ha)
      have em : ∀ S, MeasurableSet S → ν.real S = l * (Dx.dx (es ⁻¹' S)).toReal := fun S hS => by
        rw [measureReal_def, Measure.map_apply (show Measurable es from e.symm.continuous.measurable) hS, Measure.smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le]
      rw [em _ measurableSet_closedBall, em _ (Ann_closed hχ 1).measurableSet, eO, eA]
      rw [ENNReal.toReal_mul, ENNReal.toReal_one] at h1
      linear_combination l ^ 2 * h1
    have hy : Dy.dx.real O * (‖c0‖⁻¹ * Dy.dx.real (Ann χ 1)) = 1 := by
      rw [← real_mul _ c00 (Ann_closed hχ 1).measurableSet]
      have h1 := congrArg ENNReal.toReal Dy.self
      rw [ENNReal.toReal_mul, ENNReal.toReal_one] at h1
      refine Eq.trans ?_ h1
      congr 2
      · congr 1; ext a; simp [O]
      · congr 1; ext b
        simp only [Set.mem_preimage, Ann, Set.mem_setOf_eq, hχe, hψ, norm_one, map_mul, hc0']
        exact forall₂_congr fun a _ => by rw [show c * φ b * φ a = c * (φ a * φ b) by ring]
    have hl2 : l ^ 2 = ‖c0‖⁻¹ := by
      rw [← hn, hc0', ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num [Real.rpow_neg_one]
    rw [hball, hAnn, hνS]
    rw [hνS, hνS, hl2] at hx
    have c0p : 0 < ‖c0‖ := norm_pos_iff.2 c00
    have hy' : Dy.dx.real O * Dy.dx.real (Ann χ 1) = ‖c0‖ := by field_simp at hy; linarith
    have hκpos : (0 : ℝ) ≤ κ := κ.2
    have hκ1 : (κ : ℝ) * ‖c0‖ = 1 := by
      have : ((κ : ℝ) * ‖c0‖) ^ 2 = 1 := by field_simp at hx; nlinarith
      nlinarith [mul_nonneg hκpos c0p.le]
    field_simp
    linear_combination hκ1 + (κ : ℝ) * hy'
end ArtinGaloisProofs.SplitInversionFormula
