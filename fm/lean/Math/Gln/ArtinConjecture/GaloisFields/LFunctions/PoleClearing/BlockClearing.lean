import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.MajorantSummable
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Places} {h m : ℕ}

theorem block_clearing (hB : ∀ p : B.P, 1 ≤ nm p) (A : Finset (Fin h)) (ι y' : ℝ) (hι : 0 < ι) (hy : 0 ≤ y')
    (cc : Fin h → B.P → ℂ) (ee : B.P → ℂ) (dm dp hmb hpb : Fin m → B.P → ℂ) (ω l : ℂ) (E : B.P → ℂ)
    (hω : ∀ p : B.P, ‖(nm p : ℂ) ^ ω‖ = (nm p : ℝ) ^ (y' + ι))
    (hl : ∀ p : B.P, ‖(nm p : ℂ) ^ (-l)‖ = (nm p : ℝ) ^ (-(3 * y' + ι)))
    (hm : ∀ j p, ‖hmb j p‖ = ‖dm j p‖ * (nm p : ℝ) ^ y')
    (hp : ∀ j p, ‖hpb j p‖ = ‖dp j p‖ * (nm p : ℝ) ^ (-y'))
    (hE : ∀ p, ‖E p‖ ≤ 2 * ‖ee p‖ * (nm p : ℝ) ^ (-(y' + ι)))
    (hsum : Summable (SquareSumMajorant cc ee dm dp ι))
    (X : (Fin h → ℂ) → ℂ)
    (hX : ∀ z : Fin h → ℂ, (∀ k, (z k).re = 2 * y' + 2 * ι) → X z = exp (∑' p,
      (E p + ∑ k, cc k p * (nm p : ℂ) ^ (-(z k)) * (nm p : ℂ) ^ ω * (1 - (nm p : ℂ) ^ (-l))) * DifferenceSumAtConjugate hmb hpb p))
    (q : ℂ[X]) (Gb : Fin h → Fin m → ℂ → ℂ) (σ : Fin m → ℂ) (γ' Kb Cc M : ℝ) (Λ : Fin h → Fin m → ℝ)
    (hγ : 0 ≤ γ') (hΛ : ∀ k j, 1 ≤ Λ k j)
    (hGa : ∀ k j, AnalyticOnNhd ℂ (Gb k j) {v | -γ' ≤ v.re ∧ v.re ≤ 1})
    (hGb : ∀ k j (v : ℂ), -γ' ≤ v.re → v.re ≤ 1 → ‖Gb k j v‖ ≤ Kb * (Λ k j * (1 + ‖v‖)) ^ Cc)
    (hGe : ∀ k j (ζ : ℂ), ζ.re = 2 * y' + 2 * ι →
      Gb k j (ζ - σ j) = q.eval (exp (ζ - σ j)) * exp (ser (badPairingCoefficient cc ω hmb k j) ζ))
    (hreg : ∀ j, -γ' ≤ 2 * ι - (σ j).re) (hreg2 : ∀ j, 2 * y' + 2 * ι - (σ j).re ≤ 1)
    (hM : ∀ k j, ‖(q.leadingCoeff * exp (-σ j) ^ q.natDegree)⁻¹‖ * Kb * (Λ k j * (1 + ‖σ j‖)) ^ (max Cc 0) ≤ M) :
    ∃ Xh : (Fin h → ℂ) → ℂ, ContinuousOn Xh (StripLineRegion A (2 * ι) (2 * y' + 2 * ι)) ∧
      (∀ z ∈ StripLineRegion A (2 * ι) (2 * y' + 2 * ι), ‖Xh z‖ ≤ (Real.exp (4 * m * ∑' p, SquareSumMajorant cc ee dm dp ι p) *
        ∏ _k : Fin h, (Real.exp (3 * m * ∑' p, SquareSumMajorant cc ee dm dp ι p) *
          ∏ _j : Fin m, (max M 1 * Real.exp (∑' p, SquareSumMajorant cc ee dm dp ι p)))) *
        ∏ k, (1 + ‖z k‖) ^ (max Cc 0 * m)) ∧
      (∀ z ∈ StripLineRegion A (2 * ι) (2 * y' + 2 * ι), ∀ k ∈ A,
        DifferentiableOn ℂ (fun w => Xh (Function.update z k w)) (strip (2 * ι) (2 * y' + 2 * ι))) ∧
      ∀ z : Fin h → ℂ, (∀ k, (z k).re = 2 * y' + 2 * ι) →
        Xh z = X z * ∏ k ∈ A, (∏ j, MonicRescaling q (exp (-σ j))).eval (exp (z k)) := by
  set SS := ∑' p, SquareSumMajorant cc ee dm dp ι p
  have hab : 2 * ι ≤ 2 * y' + 2 * ι := by linarith
  have Snn : ∀ p, 0 ≤ SquareSumMajorant cc ee dm dp ι p := majorant_nonneg cc ee dm dp ι
  have hSS : 0 ≤ SS := tsum_nonneg Snn
  have sg : ∀ k, Summable fun p => ‖gam cc ω l hmb hpb k p‖ * (nm p : ℝ) ^ (-(2 * ι)) := fun k =>
    Summable.of_nonneg_of_le (fun p => by positivity)
      (fun p => gam_bd hB cc ee dm dp hmb hpb ω l ι y' hι.le hy hω hl hm hp k p) (hsum.mul_left _)
  have sb : ∀ k j, Summable fun p => ‖badPairingCoefficient cc ω hmb k j p‖ * (nm p : ℝ) ^ (-(2 * y' + 2 * ι)) := fun k j =>
    Summable.of_nonneg_of_le (fun p => by positivity)
      (fun p => norm_bet_mul_rpow_le_majorant hB cc ee dm dp hmb ω ι y' hω hm k j p) hsum
  have tg : ∀ k, ∑' p, ‖gam cc ω l hmb hpb k p‖ * (nm p : ℝ) ^ (-(2 * ι)) ≤ 3 * m * SS := fun k => by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun p => gam_bd hB cc ee dm dp hmb hpb ω l ι y' hι.le hy hω hl hm hp k p)
      (sg k) (hsum.mul_left _)
  have tb : ∀ k j, ∑' p, ‖badPairingCoefficient cc ω hmb k j p‖ * (nm p : ℝ) ^ (-(2 * y' + 2 * ι)) ≤ SS := fun k j =>
    Summable.tsum_le_tsum (fun p => norm_bet_mul_rpow_le_majorant hB cc ee dm dp hmb ω ι y' hω hm k j p) (sb k j) hsum
  have sE : Summable fun p => ‖E p * DifferenceSumAtConjugate hmb hpb p‖ :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _)
      (fun p => E_bd hB cc ee dm dp hmb hpb ι y' E hm hp hι.le hy hE p) (hsum.mul_left _)
  have tE : ‖∑' p, E p * DifferenceSumAtConjugate hmb hpb p‖ ≤ 4 * m * SS := by
    refine (norm_tsum_le_tsum_norm sE).trans ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun p => E_bd hB cc ee dm dp hmb hpb ι y' E hm hp hι.le hy hE p) sE
      (hsum.mul_left _)
  obtain ⟨Xh, h1, h2, h3, h4⟩ := block (m := m) hab A X (∑' p, E p * DifferenceSumAtConjugate hmb hpb p)
    (fun k => ser (gam cc ω l hmb hpb k)) (fun k j => ser (badPairingCoefficient cc ω hmb k j))
    (fun k j ζ => (q.leadingCoeff * exp (-σ j) ^ q.natDegree)⁻¹ * Gb k j (ζ - σ j))
    (fun j => MonicRescaling q (exp (-σ j))) M (max Cc 0) (fun _ => 3 * m * SS) (fun _ _ => SS) (le_max_right _ _)
    (fun _ _ => hSS)
    (fun k => ⟨ser_cont hB _ (sg k), ser_diff hB _ (sg k) _ (strip_open _ _) (fun ζ hζ => hζ.1.le),
      fun ζ hζ => (ser_bd hB _ (sg k) hζ).trans (tg k)⟩)
    (fun k j => ⟨(ser_cont hB _ (sb k j)).mono fun ζ (hζ : ζ.re = _) => hζ.ge,
      fun ζ hζ => (ser_bd hB _ (sb k j) hζ.ge).trans (tb k j)⟩)
    (fun k j => by
      obtain ⟨g1, g2, g3, g4⟩ := exists_cleared_factor (a := 2 * ι) (b := 2 * y' + 2 * ι) q (Gb k j) γ' Kb (Λ k j) Cc (σ j)
        (ser (badPairingCoefficient cc ω hmb k j)) hγ (hGa k j) (hGb k j) (hGe k j) (hreg j) (hreg2 j) (hΛ k j)
      refine ⟨g1, g2, fun ζ ha hb => (g3 ζ ha hb).trans ?_, g4⟩
      exact mul_le_mul_of_nonneg_right (hM k j) (by positivity))
    (fun z hz => by rw [hX z hz, split_tsum hB hab cc ω l E hmb hpb z hz sE.of_norm sg sb])
  refine ⟨Xh, h1, fun z hz => (h2 z hz).trans ?_, h3, h4⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 tE) (by positivity))
    (by positivity)

end ArtinGaloisProofs.BlockClearingProof
