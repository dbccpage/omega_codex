import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerSpan.ConjugationFubini
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z Topology
noncomputable section
namespace ArtinGaloisProofs.ZetaIntegralSpan₂
variable {x : LF} {n : ℕ}

theorem sum_side (μ : Measure (x.G n)) [μ.IsHaarMeasure] (J : Subgroup (x.G n)) (ν : Measure J)
    [IsProbabilityMeasure ν] (σ : Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (hJa : ∀ j ∈ J, σ.π j a = a) {r : ℕ}
    (c : Fin r → ℂ) (h : Fin r → x.G n) (P d : x.G n → ℂ) (E : x.G n → x.G n)
    (hP : Continuous P) (hd : Continuous d) (hE : Continuous E)
    (hPJ : ∀ j ∈ J, ∀ g, P (j⁻¹ * g * j) = P g) (hdc : ∀ c g, d (c * g * c⁻¹) = d g)
    (hEc : ∀ c g, E (c * g * c⁻¹) = c * E g * c⁻¹)
    (hQ : ∀ i, Integrable (fun g => P ((h i)⁻¹ * g * h i) * Λ (σ.π (E g * h i) a) * d g) μ) :
    ∫ g, P g * (∑ i, c i * ∫ j, Λ (σ.π (h i * (j : x.G n)⁻¹) (σ.π (E g) a)) ∂ν) * d g ∂μ =
      ∑ i, c i * ∫ g, P ((h i)⁻¹ * g * h i) * Λ (σ.π (E g * h i) a) * d g ∂μ := by
  have hw : Continuous fun y : x.G n => Λ (σ.π y a) := ((SymplecticTransfer.LB.orb_lc σ.smooth a).comp Λ).continuous
  have hwJ : ∀ j ∈ J, ∀ y, (fun y : x.G n => Λ (σ.π y a)) (y * j) = (fun y : x.G n => Λ (σ.π y a)) y :=
    fun j hj y => by simp only [map_mul, Module.End.mul_apply, hJa j hj]
  have hf := fun i => fubini_conj μ J ν P (fun y => Λ (σ.π y a)) d E (h i) hP hw hd hE hPJ hwJ hdc hEc (hQ i)
  have e1 : ∀ g, P g * (∑ i, c i * ∫ j, Λ (σ.π (h i * (j : x.G n)⁻¹) (σ.π (E g) a)) ∂ν) * d g =
      ∑ i, c i * ∫ j, P g * Λ (σ.π (h i * (j : x.G n)⁻¹ * E g) a) * d g ∂ν := fun g => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [map_mul, Module.End.mul_apply]
    ring
  simp_rw [e1]
  have hI : ∀ i, Integrable (fun g => c i * ∫ j, P g * Λ (σ.π (h i * (j : x.G n)⁻¹ * E g) a) * d g ∂ν) μ :=
    fun i => ((hf i).1.integral_prod_left).const_mul (c i)
  rw [integral_finsetSum _ fun i _ => hI i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, (hf i).2]

theorem det_conj (c g : x.G n) : ((c * g * c⁻¹ : x.G n).val).det = g.val.det := by
  simp only [Units.val_mul, Matrix.det_mul]
  rw [mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]

theorem continuous_norm_det_cpow₂ (s : ℂ) : Continuous fun g : x.G n => (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) :=
  (Complex.continuous_ofReal.comp (continuous_norm.comp (Continuous.matrix_det Units.continuous_val))).cpow
    continuous_const fun g => Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (GeneralLinearGroup.det g).ne_zero)

theorem mod_inv {f : x.G n → ℂ} (hf : Mod f) : Mod fun g => f g⁻¹ := by
  obtain ⟨C, M, h⟩ := hf
  exact ⟨C, M, fun g R h1 h2 => h g⁻¹ R h2 (by simpa using h1)⟩

theorem lt_sum {r : ℕ} (a : Fin r → ℝ) (i : Fin r) {t : ℝ} (ht : ∑ j, |a j| < t) : a i < t :=
  lt_of_le_of_lt ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))) ht

theorem main : ZSpanM := by
  intro _ hGrW hConv x n σ τ B μ D a b φ h2 hg hμ hinv hφ
  have hn : 0 < n := by omega
  obtain ⟨W0, ⟨Λ, a0, hΛ, rfl⟩, hW0⟩ := hg D.ψ D.cont D.ne
  have hΛ0 : Λ ≠ 0 := fun e => hW0 (by funext g; simp [e])
  obtain ⟨J, hJo, hJc, hJa, hJb, hJφ⟩ := exists_J σ τ a b hφ
  obtain ⟨r, c, h, hc⟩ := span_dual σ J hJo Λ hΛ0 (B.flip b)
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJc
  let ν : Measure J := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have hF : ∀ v, B v b = ∑ i, c i * ∫ j, Λ (σ.π (h i * (j : x.G n)⁻¹) v) ∂ν :=
    avg_formula (ν := ν) hinv hJb fun w hw => by simpa using hc w hw
  let W' : Fin r → x.G n → ℂ := fun i g => Λ (σ.π g (σ.π (h i) a))
  have hW'wh : ∀ i, W' i ∈ σ.Wh D.ψ := fun i => ⟨Λ, _, hΛ, rfl⟩
  have hW'c : ∀ i, Continuous (W' i) := fun i => ((SymplecticTransfer.LB.orb_lc σ.smooth _).comp Λ).continuous
  let φ' : Fin r → Fn x n := fun i M => φ (cj (h i)⁻¹ M)
  have hφ' : ∀ i, IsSchwartzVanishingIf false (φ' i) := fun i => isSchwartzVanishing_comp_cj hφ _
  have conv1 := fun i => hConv x n μ D (W' i) (φ' i) hn hμ (hW'c i) (hGrW x n σ D hn _ (hW'wh i)) (hφ' i)
  have conv2 := fun i => hConv x n μ D (fun g => W' i g⁻¹) (godementJacquetFourier D (φ' i)) hn hμ ((hW'c i).comp continuous_inv)
    (mod_inv (hGrW x n σ D hn _ (hW'wh i))) (conv1 i).1
  choose c1 hc1 using fun i => (conv1 i).2
  choose c2 hc2 using fun i => (conv2 i).2
  have hφJ : ∀ j ∈ J, ∀ M, φ (cj j M) = φ M := hJφ
  have hhatJ : ∀ j ∈ J, ∀ M, godementJacquetFourier D φ (cj j M) = godementJacquetFourier D φ M := fun j hj M =>
    (godementJacquetFourier_comp_cj D φ j M).symm.trans (congrArg (fun f => godementJacquetFourier D f M) (funext fun N => hJφ j hj N))
  have hφD : IsSchwartzVanishingIf false (godementJacquetFourier D φ) :=
    (hConv x n μ D (fun _ => 0) φ hn hμ continuous_const ⟨0, 0, fun g R _ _ => by simp⟩ hφ).1
  have vc : ∀ (c g : x.G n), (c⁻¹ * g * c).val = cj c⁻¹ g.val := fun c g => by simp [cj]
  have hdc : ∀ (s : ℂ) (c g : x.G n), (‖(c * g * c⁻¹ : x.G n).val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) =
      (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) := fun s c g => by rw [det_conj]
  have hPφ : ∀ j ∈ J, ∀ g : x.G n, φ (j⁻¹ * g * j).val = φ g.val := fun j hj g => by
    rw [vc]; exact hJφ _ (inv_mem hj) _
  have hPh : ∀ j ∈ J, ∀ g : x.G n, godementJacquetFourier D φ (j⁻¹ * g * j).val = godementJacquetFourier D φ g.val := fun j hj g => by
    rw [vc]; exact hhatJ _ (inv_mem hj) _
  have eφ : ∀ i (g : x.G n), φ' i g.val = φ ((h i)⁻¹ * g * h i).val := fun i g => by
    show φ (cj (h i)⁻¹ g.val) = _
    rw [← vc]
  have eh : ∀ i (g : x.G n), godementJacquetFourier D (φ' i) g.val = godementJacquetFourier D φ ((h i)⁻¹ * g * h i).val := fun i g =>
    (godementJacquetFourier_comp_cj D φ (h i)⁻¹ g.val).trans (by rw [← vc])
  have eW : ∀ i (g : x.G n), W' i g = Λ (σ.π (g * h i) a) := fun i g => by
    simp only [W', map_mul, Module.End.mul_apply]
  refine ⟨r, φ', fun i g => c i * W' i g, fun i => ⟨hφ' i, c i • Λ, σ.π (h i) a, fun u hu hu1 v => by
      simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu hu1 v]; ring, rfl⟩,
    ⟨∑ i, |c1 i|, fun s hs => ?_⟩, ⟨∑ i, |c2 i|, fun s hs => ?_⟩⟩
  · have key := sum_side μ J ν σ Λ a hJa c h (fun g => φ g.val) (fun g => (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2))
      id (hφ.1.1.continuous.comp Units.continuous_val) (continuous_norm_det_cpow₂ s) continuous_id hPφ (hdc s) (fun _ _ => rfl)
      (fun i => by
        have := hc1 i s (lt_sum c1 i hs)
        refine this.congr (Filter.Eventually.of_forall fun g => ?_)
        simp only [eφ, eW, id])
    simp only [id] at key
    unfold godementJacquetZeta₂
    simp_rw [hF]
    rw [key]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext g
    rw [eφ, eW]
    ring
  · have key := sum_side μ J ν σ Λ a hJa c h (fun g => godementJacquetFourier D φ g.val)
      (fun g => (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2)) (fun g => g⁻¹)
      (hφD.1.1.continuous.comp Units.continuous_val) (continuous_norm_det_cpow₂ s) continuous_inv hPh (hdc s)
      (fun c g => by group)
      (fun i => by
        have := hc2 i s (lt_sum c2 i hs)
        refine this.congr (Filter.Eventually.of_forall fun g => ?_)
        simp only [eh, eW])
    unfold godementJacquetZeta₂
    simp_rw [hF]
    rw [key]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext g
    rw [eh, eW]
    ring

end ArtinGaloisProofs.ZetaIntegralSpan₂
