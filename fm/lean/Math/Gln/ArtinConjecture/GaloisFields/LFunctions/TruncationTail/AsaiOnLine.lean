import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.PointwiseBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.GaussianMajorant
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
open NumberField Complex Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

theorem bdW_line_cont {m : ℕ} (π : Fin m → B.Form) (B₀ : ℝ) (p : B.P) (hp : 1 ≤ (nm p : ℝ)) :
    Continuous fun t : Fin m → ℝ => bdW W π (line B₀ t) p := by
  have h0 : ((nm p : ℕ) : ℂ) ≠ 0 := by
    norm_cast; intro h; rw [h] at hp; norm_num at hp
  simp only [bdW, Finset.sum_apply, sh, line]
  refine continuous_finset_sum _ fun a _ => ?_
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl h0))

theorem asaiProduct_line_continuous_and_bounded {m : ℕ} (hB : B.toPlaces.HasBoundedNormMultiplicity) (π : Fin m → B.Form) (K ϑ B₀ : ℝ) (hK : 0 ≤ K) (hϑ : 0 < ϑ) (hB₀ : 1 ≤ B₀)
    (hd : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) :
    ∃ CA : ℝ, Continuous (fun t : Fin m → ℝ => Apm 1 (bdW W π (line B₀ t))) ∧
      ∀ t : Fin m → ℝ, ‖Apm 1 (bdW W π (line B₀ t))‖ ≤ CA := by
  have hT := ArtinGalois.MeanValueTheory.basicEstimates_holds
  have hMo := hT.1.1 B.toPlaces hB
  have hnm : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by
    have := (hMo.1 p).2.2.2; have : (2 : ℝ) ≤ nm p := by exact_mod_cast this
    linarith
  have hbar : ∀ p : B.P, nm (bar p) = nm p := fun p => (hMo.1 p).2.1
  have hs1 : Summable fun p : B.P => (m * K) * (nm p : ℝ) ^ (-ϑ - B₀) := by
    have := hMo.2.2.1 (ϑ + B₀) (by linarith)
    exact (this.congr fun p => by congr 1; ring).mul_left _
  have hs2 : Summable fun p : B.P => (m * K) * (m * K) * (nm p : ℝ) ^ (-1 - ϑ) := by
    have := hMo.2.2.1 (1 + ϑ) (by linarith)
    exact (this.congr fun p => by congr 1; ring).mul_left _
  have hb : ∀ t p, ‖bdW W π (line B₀ t) p‖ ≤ m * K * (nm p : ℝ) ^ (-ϑ - B₀) := fun t p =>
    bdW_le W π _ K ϑ B₀ hK hd (fun a => by simp [line]) p (hnm p)
  have hdeg : ∀ p : B.P, 1 ≤ ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ := fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : (1 : ℝ) ≤ deg p := by
      unfold deg; exact_mod_cast (p.1.2.2).pos
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (deg p) := Real.sqrt_le_sqrt this
  have hmu : ∀ p : B.P, ‖mu p‖ ≤ 1 := fun p => by unfold mu; split_ifs <;> simp
  have hT1 : ∀ p t, ‖mu p * bdW W π (line B₀ t) p / ((Real.sqrt (deg p) : ℝ) : ℂ)‖ ≤ (m * K) * (nm p : ℝ) ^ (-ϑ - B₀) := by
    intro p t
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith [hdeg p])]
    have h1 := hb t p
    have h0 : 0 ≤ (m * K) * (nm p : ℝ) ^ (-ϑ - B₀) := by positivity
    calc ‖mu p‖ * ‖bdW W π (line B₀ t) p‖ ≤ 1 * ((m * K) * (nm p : ℝ) ^ (-ϑ - B₀)) :=
          mul_le_mul (hmu p) (by linarith) (norm_nonneg _) (by norm_num)
      _ ≤ (m * K) * (nm p : ℝ) ^ (-ϑ - B₀) * ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ := by
          rw [one_mul]; exact le_mul_of_one_le_right h0 (hdeg p)
  have hT2 : ∀ p t, ‖bdW W π (line B₀ t) p * bdW W π (line B₀ t) (bar p)‖ ≤ (m * K) * (m * K) * (nm p : ℝ) ^ (-1 - ϑ) := by
    intro p t
    rw [norm_mul]
    have h1 := hb t p
    have h2 := hb t (bar p)
    rw [hbar] at h2
    have hn0 : (0 : ℝ) < nm p := by linarith [hnm p]
    have e : (nm p : ℝ) ^ (-ϑ - B₀) * (nm p : ℝ) ^ (-ϑ - B₀) = (nm p : ℝ) ^ (-2 * ϑ - 2 * B₀) := by
      rw [← Real.rpow_add hn0]; ring_nf
    have h3 : (nm p : ℝ) ^ (-2 * ϑ - 2 * B₀) ≤ (nm p : ℝ) ^ (-1 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le (hnm p) (by linarith)
    calc ‖bdW W π (line B₀ t) p‖ * ‖bdW W π (line B₀ t) (bar p)‖
        ≤ (m * K * (nm p : ℝ) ^ (-ϑ - B₀)) * (m * K * (nm p : ℝ) ^ (-ϑ - B₀)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (m * K) * (m * K) * ((nm p : ℝ) ^ (-ϑ - B₀) * (nm p : ℝ) ^ (-ϑ - B₀)) := by ring
      _ ≤ (m * K) * (m * K) * (nm p : ℝ) ^ (-1 - ϑ) := by rw [e]; gcongr
  have hc1 : Continuous fun t : Fin m → ℝ => ∑' p, mu p * bdW W π (line B₀ t) p / ((Real.sqrt (deg p) : ℝ) : ℂ) :=
    continuous_tsum (fun p => ((continuous_const.mul (bdW_line_cont W π B₀ p (hnm p))).div_const _)) hs1
      (fun p t => hT1 p t)
  have hc2 : Continuous fun t : Fin m → ℝ => ∑' p, bdW W π (line B₀ t) p * bdW W π (line B₀ t) (bar p) :=
    continuous_tsum (fun p => (bdW_line_cont W π B₀ p (hnm p)).mul (bdW_line_cont W π B₀ (bar p) (hnm (bar p)))) hs2
      (fun p t => hT2 p t)
  refine ⟨Real.exp ((∑' p : B.P, (m * K) * (nm p : ℝ) ^ (-ϑ - B₀)) +
    (∑' p : B.P, (m * K) * (m * K) * (nm p : ℝ) ^ (-1 - ϑ)) / 2), ?_, fun t => ?_⟩
  · unfold Apm pr
    exact ((continuous_const.mul hc1).add (hc2.div_const _)).cexp
  · unfold Apm pr
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have e1 : ‖(((1 : ℤˣ) : ℤ) : ℂ) * ∑' p, mu p * bdW W π (line B₀ t) p / ((Real.sqrt (deg p) : ℝ) : ℂ)‖ ≤
        ∑' p : B.P, (m * K) * (nm p : ℝ) ^ (-ϑ - B₀) := by
      simp only [Units.val_one, Int.cast_one, one_mul]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact hs1.of_nonneg_of_le (fun p => norm_nonneg _) fun p => hT1 p t
      · exact (hs1.of_nonneg_of_le (fun p => norm_nonneg _) fun p => hT1 p t).tsum_le_tsum (fun p => hT1 p t) hs1
    have e2 : ‖(∑' p, bdW W π (line B₀ t) p * bdW W π (line B₀ t) (bar p)) / 2‖ ≤
        (∑' p : B.P, (m * K) * (m * K) * (nm p : ℝ) ^ (-1 - ϑ)) / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      gcongr
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact hs2.of_nonneg_of_le (fun p => norm_nonneg _) fun p => hT2 p t
      · exact (hs2.of_nonneg_of_le (fun p => norm_nonneg _) fun p => hT2 p t).tsum_le_tsum (fun p => hT2 p t) hs2
    linarith

end ArtinGaloisProofs.MeanTailBound
