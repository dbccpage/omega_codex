import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.CoefficientBounds
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Places} {h m : ℕ}

theorem E_bd (hB : ∀ p : B.P, 1 ≤ nm p) (cc : Fin h → B.P → ℂ) (ee : B.P → ℂ) (dm dp : Fin m → B.P → ℂ)
    (hmb hpb : Fin m → B.P → ℂ) (ι y' : ℝ) (E : B.P → ℂ)
    (hm : ∀ j p, ‖hmb j p‖ = ‖dm j p‖ * (nm p : ℝ) ^ y')
    (hp : ∀ j p, ‖hpb j p‖ = ‖dp j p‖ * (nm p : ℝ) ^ (-y'))
    (hι : 0 ≤ ι) (hy : 0 ≤ y')
    (hE : ∀ p, ‖E p‖ ≤ 2 * ‖ee p‖ * (nm p : ℝ) ^ (-(y' + ι))) (p : B.P) :
    ‖E p * DifferenceSumAtConjugate hmb hpb p‖ ≤ 4 * m * SquareSumMajorant cc ee dm dp ι p := by
  have hN : (1 : ℝ) ≤ nm p := by exact_mod_cast hB p
  have hN0 : (0 : ℝ) < nm p := by linarith
  set N : ℝ := (nm p : ℝ)
  have hJ : ‖DifferenceSumAtConjugate hmb hpb p‖ ≤ ∑ j, (‖dm j p‖ * N ^ y' + ‖dp j p‖ * N ^ (-y')) := by
    unfold DifferenceSumAtConjugate
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [hm, hp]
  have S0 := (sq_le_majorant cc ee dm dp ι p).2.1
  have ht : ∀ j, 2 * ‖ee p‖ * N ^ (-(y' + ι)) * (‖dm j p‖ * N ^ y' + ‖dp j p‖ * N ^ (-y')) ≤
      4 * SquareSumMajorant cc ee dm dp ι p := by
    intro j
    have t1 : ‖ee p‖ * ‖dm j p‖ * N ^ (-(y' + ι) + y') ≤ SquareSumMajorant cc ee dm dp ι p :=
      (key hN (norm_nonneg _) (norm_nonneg _) (by linarith)).trans
        (xy_le S0 ((sq_le_majorant cc ee dm dp ι p).2.2.1 j))
    have t2 : ‖ee p‖ * ‖dp j p‖ * N ^ (-(y' + ι) + (-y')) ≤ SquareSumMajorant cc ee dm dp ι p :=
      (key hN (norm_nonneg _) (norm_nonneg _) (by linarith)).trans
        (xy_le S0 ((sq_le_majorant cc ee dm dp ι p).2.2.2 j))
    rw [Real.rpow_add hN0] at t1 t2
    nlinarith
  rw [norm_mul]
  calc ‖E p‖ * ‖DifferenceSumAtConjugate hmb hpb p‖ ≤ 2 * ‖ee p‖ * N ^ (-(y' + ι)) * ∑ j, (‖dm j p‖ * N ^ y' + ‖dp j p‖ * N ^ (-y')) :=
        mul_le_mul (hE p) hJ (norm_nonneg _) (by positivity)
    _ = ∑ j, 2 * ‖ee p‖ * N ^ (-(y' + ι)) * (‖dm j p‖ * N ^ y' + ‖dp j p‖ * N ^ (-y')) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _j : Fin m, 4 * SquareSumMajorant cc ee dm dp ι p := Finset.sum_le_sum fun j _ => ht j
    _ = 4 * m * SquareSumMajorant cc ee dm dp ι p := by simp; ring

theorem summable_majorant_and_tsum_le (cc : Fin h → B.P → ℂ) (ee : B.P → ℂ) (dm dp : Fin m → B.P → ℂ) (ι L : ℝ)
    (hc : ∀ k, Summable (fun p => U (cc k) ι p ^ 2) ∧ ∑' p, U (cc k) ι p ^ 2 ≤ L)
    (he : Summable (fun p => U ee ι p ^ 2) ∧ ∑' p, U ee ι p ^ 2 ≤ L)
    (hdm : ∀ j, Summable (fun p => U (dm j) ι p ^ 2) ∧ ∑' p, U (dm j) ι p ^ 2 ≤ L)
    (hdp : ∀ j, Summable (fun p => U (dp j) ι p ^ 2) ∧ ∑' p, U (dp j) ι p ^ 2 ≤ L) :
    Summable (SquareSumMajorant cc ee dm dp ι) ∧ ∑' p, SquareSumMajorant cc ee dm dp ι p ≤ (h + 1 + 2 * m) * L := by
  have s1 : Summable fun p => ∑ k, U (cc k) ι p ^ 2 := summable_sum fun k _ => (hc k).1
  have s2 : Summable fun p => ∑ j, (U (dm j) ι p ^ 2 + U (dp j) ι p ^ 2) :=
    summable_sum fun j _ => (hdm j).1.add (hdp j).1
  have hs : Summable (SquareSumMajorant cc ee dm dp ι) := (s1.add he.1).add s2
  refine ⟨hs, ?_⟩
  unfold SquareSumMajorant
  rw [Summable.tsum_add (s1.add he.1) s2, Summable.tsum_add s1 he.1, Summable.tsum_finsetSum fun k _ => (hc k).1,
    Summable.tsum_finsetSum fun j _ => (hdm j).1.add (hdp j).1]
  have a1 : ∑ k, ∑' p, U (cc k) ι p ^ 2 ≤ ∑ _k : Fin h, L := Finset.sum_le_sum fun k _ => (hc k).2
  have a2 : ∑ j, ∑' p, (U (dm j) ι p ^ 2 + U (dp j) ι p ^ 2) ≤ ∑ _j : Fin m, 2 * L :=
    Finset.sum_le_sum fun j _ => by
      rw [Summable.tsum_add (hdm j).1 (hdp j).1]; linarith [(hdm j).2, (hdp j).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a1 a2
  nlinarith [he.2]

end ArtinGaloisProofs.BlockClearingProof
