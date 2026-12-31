import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConvergence.FourierTransformSchwartz
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConvergence.DeterminantPowerIntegrable
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.z6conv
variable {x : LF} {n : ℕ}

theorem conv_int (μ : Measure (x.G n)) [μ.IsHaarMeasure] {f : x.G n → ℂ} {φ : Fn x n} (hn : 0 < n) (hf : Continuous f)
    (hm : Mod f) (hφ : IsSchwartzVanishingIf false φ) : ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    Integrable (fun g => φ g.val * f g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2)) μ := by
  obtain ⟨r, R, -, hR, -, hsupp⟩ := per_supp (x := x) (n := n) (φ := φ) hφ.1.1 hφ.1.2
  obtain ⟨C, M, hC⟩ := hm
  have hc : Continuous φ := hφ.1.1.continuous
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hφ.1.2
  obtain ⟨t, ht⟩ := det_fin μ hR
  refine ⟨t + M, fun s hs => ⟨?_, ?_⟩⟩
  · refine Continuous.aestronglyMeasurable (((hc.comp Units.continuous_val).mul hf).mul ?_)
    exact ((continuous_ofReal.comp det_cont).cpow continuous_const fun g => Or.inl (by simpa using det_pos g))
  · set z : ℂ := s + ((n : ℂ) - 1) / 2
    have hz : (t : ℝ) + M ≤ z.re := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp [z]; linarith
    set u : ℝ := z.re - t - M
    have hu : 0 ≤ u := by simp only [u]; linarith
    have hR0 : 0 < R := one_pos.trans_le hR
    let K : ℝ := |B| * (|C| * (R ^ n * R ^ n) ^ M) * (R ^ n) ^ u
    have hb : ∀ g : x.G n, ‖φ g.val * f g * (‖g.val.det‖ : ℂ) ^ z‖ₑ ≤ ENNReal.ofReal K *
        (Bd x n R).indicator (fun g => ENNReal.ofReal (‖g.val.det‖ ^ t)) g := fun g => by
      by_cases h0 : φ g.val = 0
      · simp [h0]
      have hg : ∀ i j, ‖g.val i j‖ ≤ R := ArtinGaloisProofs.LaurentPolynomialValue.mem_box.1 (hsupp _ h0)
      rw [Set.indicator_of_mem (show g ∈ Bd x n R from hg), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      set d := ‖g.val.det‖
      have hd : 0 < d := det_pos g
      have hdR : d ≤ R ^ n := det_bd hR0.le _ hg
      have hRn : R ≤ R ^ n := le_self_pow₀ hR hn.ne'
      have b1 : ∀ i j, ‖g.val i j‖ ≤ R ^ n * R ^ n / d := fun i j => (hg i j).trans (by
        rw [le_div_iff₀ hd]; exact mul_le_mul hRn hdR hd.le (pow_nonneg hR0.le n))
      have b2 : ∀ i j, ‖g⁻¹.val i j‖ ≤ R ^ n * R ^ n / d := fun i j => (inv_bd hR g hg i j).trans (by
        gcongr; exact le_mul_of_one_le_right (pow_nonneg hR0.le n) (one_le_pow₀ hR))
      have hf' : ‖f g‖ ≤ |C| * (R ^ n * R ^ n) ^ M / d ^ M := (hC g _ b1 b2).trans (by
        rw [mul_div_assoc |C|, ← div_pow]; gcongr; exact le_abs_self C)
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hd]
      have ez : d ^ z.re = d ^ t * d ^ M * d ^ u := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hd, ← Real.rpow_add hd]
        congr 1; simp only [u]; ring
      calc ‖φ g.val‖ * ‖f g‖ * d ^ z.re ≤ |B| * (|C| * (R ^ n * R ^ n) ^ M / d ^ M) * (d ^ t * d ^ M * (R ^ n) ^ u) := by
            rw [ez]; gcongr
            exact (hB _).trans (le_abs_self B)
        _ = K * d ^ t := by simp only [K]; field_simp
    refine lt_of_le_of_lt (lintegral_mono hb) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht

end ArtinGaloisProofs.z6conv

theorem ArtinGalois.Z.conv_holds : ArtinGalois.Z.Conv := by
  unfold ArtinGalois.Z.Conv
  intro x n μ D f φ hn hμ hf hm hφ
  exact ⟨ArtinGaloisProofs.z6conv.isSchwartzVanishing_godementJacquetFourier D hφ, ArtinGaloisProofs.z6conv.conv_int μ hn hf hm hφ⟩
