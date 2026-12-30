import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Unfolding.TriangularIntegralFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.LeftTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma zero_lt_modulus_of_ne {x : 𝕜} (h : x ≠ 0) : 0 < md x := pow_pos (norm_pos_iff.2 h) _

lemma mp_real {t : 𝕜} (h : t ≠ 0) (x : ℝ) : ((md t ^ x : ℝ) : ℂ) = mp t (x : ℂ) := by
  unfold mp; rw [Real.rpow_def_of_pos (zero_lt_modulus_of_ne h), Complex.ofReal_exp]; push_cast; ring_nf

lemma mp_add (a : 𝕜) (z z' : ℂ) : mp a z * mp a z' = mp a (z + z') := by
  unfold mp; rw [← Complex.exp_add]; ring_nf

lemma modulusPow_eq_prod_of_modulus_eq {x : 𝕜} {ι : Type} (s : Finset ι) (y : ι → 𝕜) (hy : ∀ a ∈ s, y a ≠ 0) (h : md x = ∏ a ∈ s, md (y a)) (z : ℂ) : mp x z = ∏ a ∈ s, mp (y a) z := by
  unfold mp
  rw [h, Real.log_prod (fun a ha => (zero_lt_modulus_of_ne (hy a ha)).ne'), ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

lemma detUnit_map_mul (g h : GL (Fin r) 𝕜) : dt (g * h) = dt g * dt h := by unfold dt; exact map_mul _ _ _

lemma detUnit_of_unipotent (y : GL (Fin r) 𝕜) (hy : Uni y) : dt y = 1 := Units.ext (GeneralLinearForms.Proofs₂.CellParametrisation.det_uni y hy)

lemma section_unfolding_pointwise (hflw : PrincipalSeriesLowerTriangularValues) (n : ℕ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X) (κ : 𝕜ˣ → ℂ) (hκ : ∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → κ (w * t) = κ t)
    (Av : ℂ) (o : GL (Fin r) 𝕜) (b : Tri r → 𝕜) (ho : IsUnitaryGL o) (hb : ∀ a, b (dgT a) ≠ 0) :
    Av * f (wl r * (ArchimedeanWhittakerIntegrals.lw b * o)) * (mp (ArchimedeanWhittakerIntegrals.lw b * o).val.det (0 - ((n : ℂ) - r) / 2) * κ (dt (ArchimedeanWhittakerIntegrals.lw b * o))) * ((∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1) : ℝ) : ℂ) =
      f (wl r * o) * Av * (∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du b a) * ((md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)) * κ (∏ a, ArchimedeanRankinSelberg.du b a) := by
  obtain ⟨e1, e2⟩ := hflw 𝕜 r X f hf b o hb
  have hdet : md (ArchimedeanWhittakerIntegrals.lw b * o).val.det = ∏ a, md (b (dgT a)) := by
    have : (ArchimedeanWhittakerIntegrals.lw b).val.det = ∏ a, b (dgT a) := by
      have q := congrArg Units.val e2
      rw [Units.coe_prod] at q
      rw [← Finset.prod_congr rfl fun a _ => diagUnit_val₅ b a (hb a), ← q]; rfl
    rw [Units.val_mul, det_mul, GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.modulus_map_mul, modulus_det_of_unitary o ho, mul_one, this, modulus_prod₄]
  have hk : κ (dt (ArchimedeanWhittakerIntegrals.lw b * o)) = κ (∏ a, ArchimedeanRankinSelberg.du b a) := by
    rw [detUnit_map_mul, e2, mul_comm]
    exact hκ _ _ (GeneralLinearForms.Proofs₂.LeftMajorant.norm_det_eq_one_of_unitary o ho)
  rw [e1, hk, modulusPow_eq_prod_of_modulus_eq Finset.univ (fun a => b (dgT a)) (fun a _ => hb a) hdet, Complex.ofReal_prod]
  have key : (∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du b a) * mp (b (dgT a)) ((a.val : ℂ) - ((r : ℂ) - 1) / 2)) * (∏ a : Fin r, mp (b (dgT a)) (0 - ((n : ℂ) - r) / 2)) *
      (∏ a : Fin r, ((md (b (dgT a)) ^ (-(a.val : ℝ) - 1) : ℝ) : ℂ)) = ∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du b a) * ((md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [mp_real (hb a), mp_real (hb a), mul_assoc, mul_assoc, mp_add, mp_add]
    congr 2
    push_cast; ring
  rw [← key]; ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma ae_nz (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : ∀ᵐ b : Tri r → 𝕜 ∂(Measure.pi fun _ => μ), ∀ a, b (dgT a) ≠ 0 := by
  rw [ae_all_iff]
  intro a
  have h0 : ∀ᵐ x : 𝕜 ∂μ, x ≠ 0 := by
    have : ({0}ᶜ : Set 𝕜) ∈ ae μ := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [this] with x hx using hx
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Tri r => μ) (dgT a)).ae h0

lemma ae_good (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) :
    ∀ᵐ p : GL (Fin r) 𝕜 × (Tri r → 𝕜) ∂(ν.prod (Measure.pi fun _ => μ)), IsUnitaryGL p.1 ∧ ∀ a, p.2 (dgT a) ≠ 0 := by
  have := hν.1
  have h1 : ∀ᵐ p ∂ν.prod (Measure.pi fun _ : Tri r => μ), IsUnitaryGL p.1 := Measure.quasiMeasurePreserving_fst.ae hν.2.1
  have h2 : ∀ᵐ p ∂ν.prod (Measure.pi fun _ : Tri r => μ), ∀ a, p.2 (dgT a) ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (ae_nz μ)
  filter_upwards [h1, h2] with p a b using ⟨a, b⟩

end GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
