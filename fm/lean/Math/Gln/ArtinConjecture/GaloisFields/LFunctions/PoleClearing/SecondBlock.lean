import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.BlockClearing
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Base}

theorem one_le_nm₃ {W : TowerWithFamilies B} {c : Consts} (hW : W.Ax c) (p : B.P) : 1 ≤ nm p := by
  have h2 : 2 ≤ B.q (pl p) := hW.pl.1 (pl p)
  unfold nm; exact Nat.one_le_pow _ _ (by omega)

theorem conj_npow (k : ℕ) (n : ℂ) : conj ((k : ℂ) ^ n) = (k : ℂ) ^ conj n := by
  have := Complex.cpow_conj (k : ℂ) n (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne)
  rw [Complex.conj_natCast] at this; exact this.symm

theorem first_block_on_lines (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ)
    (z : Fin h → ℂ) (hz : ∀ k, (z k).re = 2 * y' + 2 * W.ι i) (p : B.P) :
    aZ W i ψ y' u υ α z p = W.φ p * (nm p : ℂ) ^ (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (tz υ α z))) *
        (1 - (nm p : ℂ) ^ (-(ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' (tz υ α z)))) +
      ∑ k, st (off W.S (dt B (ψ k))) p * (nm p : ℂ) ^ (-(z k)) * (nm p : ℂ) ^ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (tz υ α z)) *
        (1 - (nm p : ℂ) ^ (-(ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' (tz υ α z)))) := by
  have hl : ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' (tz υ α z) = z := by
    funext a; apply Complex.ext <;> simp [ArtinGalois.CoefficientwiseIntegralClaims.lz, tz, hz a]
  simp only [aZ, ArtinGalois.CoefficientwiseIntegralClaims.Θ, ArtinGalois.CoefficientwiseIntegralClaims.Θφ, ArtinGalois.CoefficientwiseIntegralClaims.Θψ, hl, az, sh, Pi.add_apply, Pi.sub_apply, neg_neg, Finset.sum_apply]
  rw [show ∀ (f : Fin h → ℂ) (x y : ℂ), ∑ k, f k * x * y = (∑ k, f k) * x * y from fun f x y => by
    rw [Finset.sum_mul, Finset.sum_mul]]
  ring

theorem aZ'_line (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form) (y' : ℝ) (u : ℂ) (υ α : ℝ)
    (z : Fin h → ℂ) (hz : ∀ k, (z k).re = 2 * y' + 2 * W.ι i) (p : B.P) :
    starThetaCoefficients W i ψ y' u υ α z p = st W.φ p * (nm p : ℂ) ^ (-conj (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (tz' υ α z))) *
                          (1 - (nm p : ℂ) ^ (-conj (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' (tz' υ α z)))) +
      ∑ k, off W.S (dt B (ψ k)) p * (nm p : ℂ) ^ (-(z k)) * (nm p : ℂ) ^ conj (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (tz' υ α z)) *
        (1 - (nm p : ℂ) ^ (-conj (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' (tz' υ α z)))) := by
  have hl : ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' (tz' υ α z) = fun a => conj (z a) := by
    funext a; apply Complex.ext <;> simp [ArtinGalois.CoefficientwiseIntegralClaims.lz, tz', hz a]
  simp only [starThetaCoefficients, st, ArtinGalois.CoefficientwiseIntegralClaims.Θ, ArtinGalois.CoefficientwiseIntegralClaims.Θφ, ArtinGalois.CoefficientwiseIntegralClaims.Θψ, hl, az, sh, Pi.add_apply, Pi.sub_apply, neg_neg, Finset.sum_apply,
    (bar_bar_and_norm_bar_and_place_bar p).1, (bar_bar_and_norm_bar_and_place_bar p).2.1, map_add, map_sub, map_mul, map_sum, conj_npow, Complex.conj_conj, map_one, map_neg]
  rw [show ∀ (f : Fin h → ℂ) (x y : ℂ), ∑ k, f k * x * y = (∑ k, f k) * x * y from fun f x y => by
    rw [Finset.sum_mul, Finset.sum_mul]]
  ring

theorem pr_sh_eq_ser_bet {W : TowerWithFamilies B} {c : Consts} (hW : W.Ax c) {h : ℕ} (cc : Fin h → B.P → ℂ) (ω : ℂ)
    (cf : List (Ptc B)) (k : Fin h) (j : Fin cf.length) (ζ : ℂ) :
    pr (sh (cc k) (ζ - (ω + (cf.get j).2))) (W.dat (B.star (cf.get j).1)) =
      ser (badPairingCoefficient cc ω (fun j p => W.hm (cf.get j) (bar p)) k j) ζ := by
  unfold pr ser badPairingCoefficient
  refine tsum_congr fun p => ?_
  have hn : (nm p : ℂ) ≠ 0 := by exact_mod_cast (show nm p ≠ 0 by have := one_le_nm₃ hW p; omega)
  simp only [sh, TowerWithFamilies.hm, (bar_bar_and_norm_bar_and_place_bar p).2.1]
  rw [show -(ζ - (ω + (cf.get j).2)) = -ζ + ω + (cf.get j).2 by ring, cpow_add _ _ hn, cpow_add _ _ hn, neg_neg]
  ring

theorem J_bar (W : TowerWithFamilies B) (cf : List (Ptc B)) (p : B.P) :
    W.J cf (bar p) = DifferenceSumAtConjugate (fun j p => W.hm (cf.get j) (bar p)) (fun j p => W.hp (cf.get j) (bar p)) p := by
  rw [J_eval]; rfl

end ArtinGaloisProofs.BlockClearingProof
