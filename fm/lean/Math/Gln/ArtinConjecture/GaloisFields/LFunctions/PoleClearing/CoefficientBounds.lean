import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.FiniteSumFormula
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Places} {h m : ℕ}

def U (x : B.P → ℂ) (ι : ℝ) (p : B.P) : ℝ := ‖x p‖ * (nm p : ℝ) ^ (-(ι / 2))

def SquareSumMajorant (cc : Fin h → B.P → ℂ) (ee : B.P → ℂ) (dm dp : Fin m → B.P → ℂ) (ι : ℝ) (p : B.P) : ℝ :=
  ∑ k, U (cc k) ι p ^ 2 + U ee ι p ^ 2 + ∑ j, (U (dm j) ι p ^ 2 + U (dp j) ι p ^ 2)

theorem U_nn (x : B.P → ℂ) (ι : ℝ) (p : B.P) : 0 ≤ U x ι p := by unfold U; positivity

theorem xy_le {x y S : ℝ} (h1 : x ^ 2 ≤ S) (h2 : y ^ 2 ≤ S) : x * y ≤ S := by
  nlinarith [sq_nonneg (x - y)]

section
variable (cc : Fin h → B.P → ℂ) (ee : B.P → ℂ) (dm dp : Fin m → B.P → ℂ) (ι : ℝ) (p : B.P)
theorem sq_le_majorant : (∀ k, U (cc k) ι p ^ 2 ≤ SquareSumMajorant cc ee dm dp ι p) ∧ U ee ι p ^ 2 ≤ SquareSumMajorant cc ee dm dp ι p ∧
    (∀ j, U (dm j) ι p ^ 2 ≤ SquareSumMajorant cc ee dm dp ι p) ∧ ∀ j, U (dp j) ι p ^ 2 ≤ SquareSumMajorant cc ee dm dp ι p := by
  have h1 : 0 ≤ ∑ k, U (cc k) ι p ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h2 : 0 ≤ ∑ j, (U (dm j) ι p ^ 2 + U (dp j) ι p ^ 2) :=
    Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 := sq_nonneg (U ee ι p)
  unfold SquareSumMajorant
  refine ⟨fun k => ?_, by linarith, fun j => ?_, fun j => ?_⟩
  · have := Finset.single_le_sum (f := fun k => U (cc k) ι p ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)
    linarith
  · have := Finset.single_le_sum (f := fun j => U (dm j) ι p ^ 2 + U (dp j) ι p ^ 2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    linarith [sq_nonneg (U (dp j) ι p)]
  · have := Finset.single_le_sum (f := fun j => U (dm j) ι p ^ 2 + U (dp j) ι p ^ 2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    linarith [sq_nonneg (U (dm j) ι p)]
theorem majorant_nonneg : 0 ≤ SquareSumMajorant cc ee dm dp ι p := le_trans (sq_nonneg _) (sq_le_majorant cc ee dm dp ι p).2.1
end

theorem key {N ι e x y : ℝ} (hN : 1 ≤ N) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : e ≤ -ι) :
    x * y * N ^ e ≤ (x * N ^ (-(ι / 2))) * (y * N ^ (-(ι / 2))) := by
  have : (x * N ^ (-(ι / 2))) * (y * N ^ (-(ι / 2))) = x * y * N ^ (-ι) := by
    rw [show (x * N ^ (-(ι / 2))) * (y * N ^ (-(ι / 2))) = x * y * (N ^ (-(ι / 2)) * N ^ (-(ι / 2))) by ring,
      ← Real.rpow_add (by linarith)]
    ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN he) (mul_nonneg hx hy)

section est
variable (hB : ∀ p : B.P, 1 ≤ nm p) (cc : Fin h → B.P → ℂ) (ee : B.P → ℂ) (dm dp : Fin m → B.P → ℂ)
  (hmb hpb : Fin m → B.P → ℂ) (ω l : ℂ) (ι y' : ℝ) (hι : 0 ≤ ι) (hy : 0 ≤ y')
  (hω : ∀ p : B.P, ‖(nm p : ℂ) ^ ω‖ = (nm p : ℝ) ^ (y' + ι))
  (hl : ∀ p : B.P, ‖(nm p : ℂ) ^ (-l)‖ = (nm p : ℝ) ^ (-(3 * y' + ι)))
  (hm : ∀ j p, ‖hmb j p‖ = ‖dm j p‖ * (nm p : ℝ) ^ y')
  (hp : ∀ j p, ‖hpb j p‖ = ‖dp j p‖ * (nm p : ℝ) ^ (-y'))
include hB hω hm

theorem norm_bet_mul_rpow_le_majorant (k : Fin h) (j : Fin m) (p : B.P) :
    ‖badPairingCoefficient cc ω hmb k j p‖ * (nm p : ℝ) ^ (-(2 * y' + 2 * ι)) ≤ SquareSumMajorant cc ee dm dp ι p := by
  have hN : (1 : ℝ) ≤ nm p := by exact_mod_cast hB p
  have hN0 : (0 : ℝ) < nm p := by linarith
  unfold badPairingCoefficient
  rw [norm_mul, norm_mul, hω, hm]
  calc ‖cc k p‖ * (nm p : ℝ) ^ (y' + ι) * (‖dm j p‖ * (nm p : ℝ) ^ y') * (nm p : ℝ) ^ (-(2 * y' + 2 * ι))
      = ‖cc k p‖ * ‖dm j p‖ * (nm p : ℝ) ^ ((y' + ι) + y' + (-(2 * y' + 2 * ι))) := by
        simp only [Real.rpow_add hN0]; ring
    _ ≤ U (cc k) ι p * U (dm j) ι p := key hN (norm_nonneg _) (norm_nonneg _) (by linarith)
    _ ≤ _ := xy_le ((sq_le_majorant cc ee dm dp ι p).1 k) ((sq_le_majorant cc ee dm dp ι p).2.2.1 j)

include hι hy hl hp in
theorem gam_bd (k : Fin h) (p : B.P) :
    ‖gam cc ω l hmb hpb k p‖ * (nm p : ℝ) ^ (-(2 * ι)) ≤ 3 * m * SquareSumMajorant cc ee dm dp ι p := by
  have hN : (1 : ℝ) ≤ nm p := by exact_mod_cast hB p
  have hN0 : (0 : ℝ) < nm p := by linarith
  set N : ℝ := (nm p : ℝ)
  have hin : ‖-((nm p : ℂ) ^ (-l)) * DifferenceSumAtConjugate hmb hpb p - ∑ j, hpb j p‖ ≤
      N ^ (-(3 * y' + ι)) * ∑ j, (‖dm j p‖ * N ^ y' + ‖dp j p‖ * N ^ (-y')) + ∑ j, ‖dp j p‖ * N ^ (-y') := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, hl]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold DifferenceSumAtConjugate
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [hm, hp]
    · refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => hp j p))
  have hterm : ∀ j, ‖cc k p‖ * N ^ (y' + ι) * (N ^ (-(3 * y' + ι)) * (‖dm j p‖ * N ^ y')) * N ^ (-(2 * ι)) +
      ‖cc k p‖ * N ^ (y' + ι) * (N ^ (-(3 * y' + ι)) * (‖dp j p‖ * N ^ (-y'))) * N ^ (-(2 * ι)) +
      ‖cc k p‖ * N ^ (y' + ι) * (‖dp j p‖ * N ^ (-y')) * N ^ (-(2 * ι)) ≤ 3 * SquareSumMajorant cc ee dm dp ι p := by
    intro j
    have S1 := (sq_le_majorant cc ee dm dp ι p).1 k
    have S2 := (sq_le_majorant cc ee dm dp ι p).2.2.1 j
    have S3 := (sq_le_majorant cc ee dm dp ι p).2.2.2 j
    have t1 : ‖cc k p‖ * N ^ (y' + ι) * (N ^ (-(3 * y' + ι)) * (‖dm j p‖ * N ^ y')) * N ^ (-(2 * ι)) ≤
        SquareSumMajorant cc ee dm dp ι p := by
      calc _ = ‖cc k p‖ * ‖dm j p‖ * N ^ ((y' + ι) + (-(3 * y' + ι)) + y' + (-(2 * ι))) := by
            simp only [Real.rpow_add hN0]; ring
        _ ≤ U (cc k) ι p * U (dm j) ι p := key hN (norm_nonneg _) (norm_nonneg _) (by linarith)
        _ ≤ _ := xy_le S1 S2
    have t2 : ‖cc k p‖ * N ^ (y' + ι) * (N ^ (-(3 * y' + ι)) * (‖dp j p‖ * N ^ (-y'))) * N ^ (-(2 * ι)) ≤
        SquareSumMajorant cc ee dm dp ι p := by
      calc _ = ‖cc k p‖ * ‖dp j p‖ * N ^ ((y' + ι) + (-(3 * y' + ι)) + (-y') + (-(2 * ι))) := by
            simp only [Real.rpow_add hN0]; ring
        _ ≤ U (cc k) ι p * U (dp j) ι p := key hN (norm_nonneg _) (norm_nonneg _) (by linarith)
        _ ≤ _ := xy_le S1 S3
    have t3 : ‖cc k p‖ * N ^ (y' + ι) * (‖dp j p‖ * N ^ (-y')) * N ^ (-(2 * ι)) ≤ SquareSumMajorant cc ee dm dp ι p := by
      calc _ = ‖cc k p‖ * ‖dp j p‖ * N ^ ((y' + ι) + (-y') + (-(2 * ι))) := by
            simp only [Real.rpow_add hN0]; ring
        _ ≤ U (cc k) ι p * U (dp j) ι p := key hN (norm_nonneg _) (norm_nonneg _) (by linarith)
        _ ≤ _ := xy_le S1 S3
    linarith
  unfold gam
  rw [norm_mul, norm_mul, hω]
  calc ‖cc k p‖ * N ^ (y' + ι) * ‖-((nm p : ℂ) ^ (-l)) * DifferenceSumAtConjugate hmb hpb p - ∑ j, hpb j p‖ * N ^ (-(2 * ι))
      ≤ ‖cc k p‖ * N ^ (y' + ι) * (N ^ (-(3 * y' + ι)) * ∑ j, (‖dm j p‖ * N ^ y' + ‖dp j p‖ * N ^ (-y')) +
          ∑ j, ‖dp j p‖ * N ^ (-y')) * N ^ (-(2 * ι)) := by gcongr
    _ = ∑ j, (‖cc k p‖ * N ^ (y' + ι) * (N ^ (-(3 * y' + ι)) * (‖dm j p‖ * N ^ y')) * N ^ (-(2 * ι)) +
      ‖cc k p‖ * N ^ (y' + ι) * (N ^ (-(3 * y' + ι)) * (‖dp j p‖ * N ^ (-y'))) * N ^ (-(2 * ι)) +
      ‖cc k p‖ * N ^ (y' + ι) * (‖dp j p‖ * N ^ (-y')) * N ^ (-(2 * ι))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ _j : Fin m, 3 * SquareSumMajorant cc ee dm dp ι p := Finset.sum_le_sum fun j _ => hterm j
    _ = 3 * m * SquareSumMajorant cc ee dm dp ι p := by simp; ring
end est

end ArtinGaloisProofs.BlockClearingProof
