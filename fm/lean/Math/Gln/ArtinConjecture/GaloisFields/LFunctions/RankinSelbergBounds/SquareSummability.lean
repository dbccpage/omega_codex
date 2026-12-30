import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.Continuation
set_option autoImplicit false
open NumberField Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4b
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem two_le_nm' (p : (places k).P) : 2 ≤ nm p :=
  le_trans ((ArtinGalois.PW.placeNormCount_holds k).1 (pl p)) (Nat.le_self_pow (PNat.ne_zero _) _)

theorem summable_norm_sh_dat_sq (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (π : (base T).Form) (K₀ : ℝ) (hK : ∀ p, ‖(base T).dat π p‖ ≤ K₀) (g : ℂ → ℂ)
    (hg : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) π π g) :
    ∀ x > (0 : ℝ), Summable fun p => ‖Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) x p‖ ^ 2 := by
  set a := Places.off (PlacesOfRealSubfield Tw) ((base T).dat π) with ha
  have hn2 : ∀ p : (places k).P, (2 : ℝ) ≤ nm p := fun p => by exact_mod_cast two_le_nm' p
  have hnpos : ∀ p : (places k).P, (0 : ℝ) < nm p := fun p => by linarith [hn2 p]
  have haK : ∀ p, ‖a p‖ ≤ K₀ := fun p => by
    simp only [ha, Places.off]; split_ifs
    · simpa using (norm_nonneg _).trans (hK p)
    · exact hK p
  have hexp : ∀ p : (places k).P, ∀ s : ℝ, Real.exp (-(s * Real.log (nm p))) = (nm p : ℝ) ^ (-s) := fun p s => by
    rw [Real.rpow_def_of_pos (hnpos p)]; ring_nf
  have hL := landau (c := fun p => ‖a p‖ ^ 2) (ℓ := fun p => Real.log (nm p)) (fun p => by positivity)
    (fun p => Real.log_le_log (by norm_num) (hn2 p))
    (fun s hs => by
      refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((summable_primePowerNorm_rpow_neg (ArtinGalois.PW.placeNormCount_holds k) hs).mul_left (K₀ ^ 2))
      rw [hexp]
      gcongr
      exact haK p)
    (fun z => g z / z)
    (hg.1.differentiableOn.div differentiableOn_id fun z hz => fun e => by simp [e] at hz)
    (fun z hz => by
      have hz0 : z ≠ 0 := fun e => by simp [e] at hz
      have h := hg.2 z hz
      simp only [if_true] at h
      rw [h, mul_div_cancel_left₀ _ hz0]
      exact Complex.exp_ne_zero _)
    (fun z hz => by
      have hz0 : z ≠ 0 := fun e => by simp [e] at hz; linarith
      have h := hg.2 z (by linarith)
      simp only [if_true] at h
      show g z / z = _
      rw [h, mul_div_cancel_left₀ _ hz0]
      change cexp (Places.pr (Places.sh a z) (Places.st a)) = _
      unfold Places.pr
      congr 1
      refine tsum_congr fun p => ?_
      simp only [Places.sh, Places.st, ArtinGaloisProofs.A6Symm.bar_bar]
      have hn0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast (hnpos p).ne'
      rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (hnpos p).le,
        mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring_nf)
  intro x hx
  refine (hL (2 * x) (by linarith)).congr fun p => ?_
  have hpos : 0 < nm p := lt_of_lt_of_le two_pos (two_le_nm' p)
  show ‖a p‖ ^ 2 * Real.exp (-(2 * x * Real.log (nm p))) = ‖a p * (nm p : ℂ) ^ (-(x : ℂ))‖ ^ 2
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpos, mul_pow, hexp]
  congr 1
  rw [Complex.neg_re, Complex.ofReal_re, ← Real.rpow_natCast, ← Real.rpow_mul (hnpos p).le]
  ring_nf

end ArtinGaloisProofs.a4b
