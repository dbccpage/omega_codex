import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.ElementarySymmetricInverse
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section nrm
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r)

theorem eLpNorm_comp_mul_right_of_invariant [Z.μ.IsMulRightInvariant] {f : RamanujanSelberg.G k r → ℂ} (hi : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g)
    (h : RamanujanSelberg.G k r) : eLpNorm (fun y => f (y * h)) 2 (Z.μ.restrict Z.D) = eLpNorm f 2 (Z.μ.restrict Z.D) := by
  have := Z.h
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun c s _ => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k r) s⟩
  have hfd : IsFundamentalDomain (RationalGeneralLinear k r) ((fun y => y * h) ⁻¹' Z.D) Z.μ :=
    Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ h).quasiMeasurePreserving
      Function.bijective_id fun a x => mul_assoc (a : RamanujanSelberg.G k r) x h
  have hm : AEStronglyMeasurable (fun y => f (y * h)) (Z.μ.restrict Z.D) ↔
      AEStronglyMeasurable f (Z.μ.restrict Z.D) :=
    (Z.fd.aestronglyMeasurable_on_iff hfd (f := fun y => f (y * h))
      fun a x => (congrArg f (mul_assoc (a : RamanujanSelberg.G k r) x h)).trans (hi a (x * h))).trans
      (((measurePreserving_mul_right Z.μ h).restrict_preimage_emb
        (MeasurableEquiv.mulRight h).measurableEmbedding Z.D).aestronglyMeasurable_comp_iff
        (MeasurableEquiv.mulRight h).measurableEmbedding (g := f))
  by_cases h0 : AEStronglyMeasurable f (Z.μ.restrict Z.D)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 h0)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hm.2 h0),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) h0,
    lintegral_fundamentalDomain_mul_right Z (f := fun y => ‖f y‖ₑ ^ (2 : ℝ≥0∞).toReal) (fun a g => by simp only [hi]) h]

theorem eLpNorm_hecke_le_card_mul [Z.μ.IsMulRightInvariant] {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg)
    (g : GL (Fin r) (v.adicCompletion k)) {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) {f : RamanujanSelberg.G k r → ℂ} (hf : Z.L2 Sg f) :
    eLpNorm (RamanujanSelberg.hecke v g f) 2 (Z.μ.restrict Z.D) ≤ J.card * eLpNorm f 2 (Z.μ.restrict Z.D) := by
  have e : RamanujanSelberg.hecke v g f = ∑ c ∈ J, fun x => f (x * RamanujanSelberg.finitePlaceEmbedding v c) := by
    funext x
    rw [ArtinGaloisProofs.a12_satake.hecke_J (hf.2.2.1 v hv) (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ x,
      Finset.sum_apply]
  rw [e]
  refine (CompatibilityTheory.MeasureTheory.eLpNorm_sum_le (fun c _ => (hf.1.comp (continuous_mul_const _)).aestronglyMeasurable) (by norm_num)).trans ?_
  simp only [Function.comp_def]
  rw [Finset.sum_congr rfl fun c _ => eLpNorm_comp_mul_right_of_invariant Z hf.2.1 _, Finset.sum_const, nsmul_eq_mul]

theorem eLpNorm_heckeWord_replicate_le_pow [Z.μ.IsMulRightInvariant] {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg)
    (g : GL (Fin r) (v.adicCompletion k)) {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) {f : RamanujanSelberg.G k r → ℂ} (hf : Z.L2 Sg f) (m : ℕ) :
    Z.L2 Sg (hkW (List.replicate m ⟨v, g⟩) f) ∧
      eLpNorm (hkW (List.replicate m ⟨v, g⟩) f) 2 (Z.μ.restrict Z.D) ≤
        (J.card : ℝ≥0∞) ^ m * eLpNorm f 2 (Z.μ.restrict Z.D) := by
  induction m with
  | zero => exact ⟨hf, by simp [hkW]⟩
  | succ m ih =>
    have e : hkW (List.replicate (m + 1) ⟨v, g⟩) f = RamanujanSelberg.hecke v g (hkW (List.replicate m ⟨v, g⟩) f) := rfl
    rw [e]
    refine ⟨sphericalL2_hecke Z hv g ih.1, (eLpNorm_hecke_le_card_mul Z hv g hJ ih.1).trans ?_⟩
    rw [pow_succ, mul_comm _ (J.card : ℝ≥0∞), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 bot_le

end nrm

theorem ae_le_of_moments {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) {N C : ℝ} (hN : 0 ≤ N) (_hC : 0 ≤ C)
    (hint : ∀ m : ℕ, Integrable (fun x => f x ^ (2 * m)) μ)
    (hmom : ∀ m : ℕ, ∫ x, f x ^ (2 * m) ∂μ ≤ C * N ^ (2 * m)) : ∀ᵐ x ∂μ, f x ≤ N := by
  have hk : ∀ j : ℕ, μ {x | N + 1 / ((j : ℝ) + 1) ≤ f x} = 0 := by
    intro j
    set a := N + 1 / ((j : ℝ) + 1) with ha
    have hj0 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have ha0 : N < a := by rw [ha]; linarith
    have hapos : 0 < a := hN.trans_lt ha0
    have hb : ∀ m : ℕ, μ.real {x | a ≤ f x} ≤ C * (N / a) ^ (2 * m) := by
      intro m
      have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => pow_nonneg (hf0 x) (2 * m)) (hint m)
        (a ^ (2 * m))
      have h2 : μ.real {x | a ≤ f x} ≤ μ.real {x | a ^ (2 * m) ≤ f x ^ (2 * m)} :=
        measureReal_mono (fun x hx => pow_le_pow_left₀ hapos.le hx _)
      have hp : 0 < a ^ (2 * m) := pow_pos hapos _
      rw [div_pow, mul_div_assoc', le_div_iff₀ hp]
      calc μ.real {x | a ≤ f x} * a ^ (2 * m) ≤ a ^ (2 * m) * μ.real {x | a ^ (2 * m) ≤ f x ^ (2 * m)} := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 hp.le
        _ ≤ _ := h1.trans (hmom m)
    have hlim : Tendsto (fun m : ℕ => C * (N / a) ^ (2 * m)) atTop (nhds 0) := by
      have h0 : 0 ≤ N / a := div_nonneg hN hapos.le
      have h1 : N / a < 1 := (div_lt_one hapos).2 ha0
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_id.const_mul_atTop' (by norm_num : (0:ℕ) < 2))
      simpa [pow_mul', Function.comp_def] using (this.const_mul C)
    have hle : μ.real {x | a ≤ f x} ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hb)
    have := le_antisymm hle measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at this
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hk)
  simp only [Set.mem_ofPred_eq, not_le] at hx
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
  exact Set.mem_iUnion.2 ⟨j, by simp only [Set.mem_ofPred_eq]; linarith⟩


section evb
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r)

theorem evalHeckeWord_replicate (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) (m : ℕ) (x : Dat k) :
    evW (List.replicate m ⟨v, g⟩) x = evX x v g⁻¹ ^ m := by
  simp [evW, List.map_replicate, List.prod_replicate]

theorem ev_bound [Z.μ.IsMulRightInvariant] {Sg : Finset (RamanujanSelberg.Pl k)} {w : RamanujanSelberg.G k r → ℂ} {ν : Measure (Dat k)}
    (hw : Z.L2 Sg w) (hν : Z.IsSphericalSpectralMeasure Sg w ν) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k))
    {J : Finset (GL (Fin r) (v.adicCompletion k))} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) :
    ∀ᵐ x ∂ν, ‖evX x v g⁻¹‖ ≤ J.card := by
  have := hν.1
  have hl : ∀ m : ℕ, ∀ p ∈ List.replicate m (⟨v, g⟩ : Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)) ++
      List.replicate m ⟨v, g⟩, p.1 ∉ Sg := by
    intro m p hp
    rw [List.mem_append, or_self, List.mem_replicate] at hp
    rw [hp.2]; exact hv
  have key : ∀ m : ℕ, (fun x => ((‖evX x v g⁻¹‖ ^ (2 * m) : ℝ) : ℂ)) =
      fun x => evW (List.replicate m ⟨v, g⟩) x * star (evW (List.replicate m ⟨v, g⟩) x) := by
    intro m; funext x
    rw [evalHeckeWord_replicate, Complex.star_def, Complex.mul_conj', norm_pow]; push_cast; ring
  set W := (eLpNorm w 2 (Z.μ.restrict Z.D)).toReal
  refine ae_le_of_moments (f := fun x => ‖evX x v g⁻¹‖) (fun x => norm_nonneg _) (Nat.cast_nonneg _)
    (sq_nonneg W) (fun m => ?_) (fun m => ?_)
  · have h := (hν.2.2 _ _ (hl m)).1
    rw [← key m] at h
    exact h.re.congr (ae_of_all _ fun x => Complex.ofReal_re _)
  · obtain ⟨hL2, hnorm⟩ := eLpNorm_heckeWord_replicate_le_pow Z hv g hJ hw m
    set F := hkW (List.replicate m (⟨v, g⟩ : Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) w with hF
    have e1 : ∫ x, ‖evX x v g⁻¹‖ ^ (2 * m) ∂ν = ∫ y in Z.D, ‖F y‖ ^ 2 ∂Z.μ := by
      have h1 := (hν.2.2 _ _ (hl m)).2
      rw [← key m] at h1
      have h2 : (fun y => F y * star (F y)) = fun y => ((‖F y‖ ^ 2 : ℝ) : ℂ) := by
        funext y; rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
      rw [h2, integral_complex_ofReal, integral_complex_ofReal] at h1
      exact_mod_cast h1
    rw [e1]
    have e2 := hL2.2.2.2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hnn : 0 ≤ ∫ y in Z.D, ‖F y‖ ^ 2 ∂Z.μ := integral_nonneg fun _ => by positivity
    have e3 : (eLpNorm F 2 (Z.μ.restrict Z.D)).toReal ^ 2 = ∫ y in Z.D, ‖F y‖ ^ 2 ∂Z.μ := by
      rw [e2, ENNReal.toReal_ofReal (by positivity)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [show ((2 : ℝ))⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow hnn two_ne_zero]
    rw [← e3]
    have hw' : eLpNorm w 2 (Z.μ.restrict Z.D) ≠ ⊤ := hw.2.2.2.eLpNorm_ne_top
    have hfin : (J.card : ℝ≥0∞) ^ m * eLpNorm w 2 (Z.μ.restrict Z.D) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hw'
    have h4 := ENNReal.toReal_mono hfin hnorm
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h4
    calc (eLpNorm F 2 (Z.μ.restrict Z.D)).toReal ^ 2 ≤ ((J.card : ℝ) ^ m * W) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg h4 2
      _ = W ^ 2 * (J.card : ℝ) ^ (2 * m) := by ring

end evb
end ArtinGaloisProofs.HeckeSpectralMeasurePair
