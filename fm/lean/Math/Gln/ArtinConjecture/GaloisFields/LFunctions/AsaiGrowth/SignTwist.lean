import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.InertPlacesSummable
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AW ArtinGalois.AW.Places

theorem off_off {B : Places} (S S' : Finset B.V) (a : B.P → ℂ) : off (S \ S') (off S' a) = off (S ∪ S') a := by
  funext p; unfold off
  by_cases h1 : pl p ∈ S' <;> by_cases h2 : pl p ∈ S <;> simp [h1, h2]

theorem norm_off_le {B : Places} (S : Finset B.V) (a : B.P → ℂ) (p : B.P) : ‖off S a p‖ ≤ ‖a p‖ := by
  unfold off; split_ifs <;> simp

theorem summable_asai_series {B : Places} (hax : B.HasBoundedNormMultiplicity) (hIn : ∀ s : ℝ, 1 / 2 < s → Summable fun p : B.P => ‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-s))
    (a : B.P → ℂ) (K θ : ℝ) (hθ : 0 < θ) (ha : ∀ p, ‖a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ)) (u : ℂ) (hu : 1 / 2 < u.re) :
    (Summable fun p => mu p * sh a u p / (Real.sqrt (deg p) : ℂ)) ∧ Summable fun p => sh a u p * sh a u (bar p) := by
  have hb := norm_sh_le' hax a K θ ha u (1 / 2) hu.le
  have hIs := hIn (θ + 1 / 2) (by linarith)
  refine ⟨Summable.of_norm_bounded ((hIs.mul_left (max K 0))) fun p => ?_,
    Summable.of_norm_bounded (summable_norm_rpow_neg hax (σ := 2 * (θ + 1 / 2)) (by linarith) |>.mul_left (max K 0 ^ 2)) fun p => ?_⟩
  · calc ‖mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖(mu p : ℂ)‖ * ‖sh a u p‖ := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact div_le_self (by positivity) (by rw [Real.one_le_sqrt]; exact_mod_cast p.1.2.2.pos)
      _ ≤ ‖(mu p : ℂ)‖ * (max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + 1 / 2))) := mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)
      _ = max K 0 * (‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-(θ + 1 / 2))) := by ring
  · have hbb := hb (bar p)
    rw [placeNorm_bar₂] at hbb
    rw [norm_mul]
    calc ‖sh a u p‖ * ‖sh a u (bar p)‖ ≤ (max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + 1 / 2))) *
          (max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + 1 / 2))) := mul_le_mul (hb p) hbb (norm_nonneg _) (by positivity)
      _ = max K 0 ^ 2 * ((nm p : ℕ) : ℝ) ^ (-(2 * (θ + 1 / 2))) := by
          have hn : (0 : ℝ) < (nm p : ℝ) := by exact_mod_cast placeNorm_pos₃ hax p
          rw [show -(2 * (θ + 1 / 2)) = -(θ + 1 / 2) + -(θ + 1 / 2) by ring, Real.rpow_add hn]; ring

theorem Apm_off_union_eq_mul_exp {B : Base} (hax : B.toPlaces.HasBoundedNormMultiplicity)
    (hIn : ∀ s : ℝ, 1 / 2 < s → Summable fun p : B.P => ‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-s))
    (a : B.P → ℂ) (K θ : ℝ) (hθ : 0 < θ) (ha : ∀ p, ‖a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ)) (S S' : Finset B.V) (c : ℤˣ)
    (u : ℂ) (hu : 1 / 2 < u.re) :
    ArtinGalois.AsaiFamilyMasses.Apm c (sh (off (S ∪ S') a) u) =
      ArtinGalois.AsaiFamilyMasses.Apm c (sh (off S' a) u) * Complex.exp (-exS (S \ S') c (off S' a) u) := by
  have ha' : ∀ p, ‖off S' a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ) := fun p => (norm_off_le S' a p).trans (ha p)
  obtain ⟨h1, h2⟩ := summable_asai_series hax hIn (off S' a) K θ hθ ha' u hu
  rw [asai_eq_off_mul_exp (S \ S') c (off S' a) u h1 h2, off_off, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    mul_one]

theorem Apm_neg_one_eq_Apm_one_twist {B : Base} (a a' tw : B.P → ℂ) (hns : ∀ p, ¬ B.split (pl p) → tw p = -1)
    (hsp : ∀ p, B.split (pl p) → tw p * tw (bar p) = 1) (h : ∀ p, a' p = tw p ^ deg p * a p) (u : ℂ) :
    ArtinGalois.AsaiFamilyMasses.Apm (-1) (sh a u) = ArtinGalois.AsaiFamilyMasses.Apm 1 (sh a' u) := by
  unfold ArtinGalois.AsaiFamilyMasses.Apm
  congr 1
  have e1 : (∑' p, mu p * sh a' u p / (Real.sqrt (deg p) : ℂ)) = -∑' p, mu p * sh a u p / (Real.sqrt (deg p) : ℂ) := by
    rw [← tsum_neg]
    refine tsum_congr fun p => ?_
    unfold mu sh
    rw [h p]
    split_ifs with hm
    · obtain ⟨hs, ho⟩ := hm
      rw [hns p hs, ho.neg_one_pow]; ring
    · simp
  have e2 : pr (sh a' u) (sh a' u) = pr (sh a u) (sh a u) := by
    unfold pr
    refine tsum_congr fun p => ?_
    unfold sh
    rw [h p, h (bar p), deg_bar]
    by_cases hs : B.split (pl p)
    · have := hsp p hs
      calc tw p ^ deg p * a p * (nm p : ℂ) ^ (-u) * (tw (bar p) ^ deg p * a (bar p) * (nm (bar p) : ℂ) ^ (-u))
          = (tw p * tw (bar p)) ^ deg p * (a p * (nm p : ℂ) ^ (-u) * (a (bar p) * (nm (bar p) : ℂ) ^ (-u))) := by ring
        _ = _ := by rw [this, one_pow, one_mul]
    · have hb : bar p = p := dif_neg hs
      rw [hb, hns p hs]
      have h1 : ((-1 : ℂ) ^ deg p) * ((-1 : ℂ) ^ deg p) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (a p * (nm p : ℂ) ^ (-u) * (a p * (nm p : ℂ) ^ (-u))) * h1
  rw [e1, e2]; push_cast; ring

def twOf {B : Places} (w : B.V → Circle) (p : B.P) : ℂ :=
  if B.split (pl p) then (if p.1.2.1 then star (w (pl p) : ℂ) else w (pl p)) else -1

theorem twOf_bar {B : Places} (w : B.V → Circle) (p : B.P) (hs : B.split (pl p)) : twOf w p * twOf w (bar p) = 1 := by
  have hb : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => hs⟩ := dif_pos hs
  have hs' : B.split (pl (bar p)) := by rw [place_bar₃]; exact hs
  have hz : (w (pl p) : ℂ) * (starRingEnd ℂ) (w (pl p) : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  unfold twOf
  rw [if_pos hs, if_pos hs', place_bar₃]
  rw [hb]
  show (if p.1.2.1 then star (w (pl p) : ℂ) else w (pl p)) * (if (!p.1.2.1) = true then star (w (pl p) : ℂ) else w (pl p)) = 1
  cases p.1.2.1 <;> simp [mul_comm] <;> exact hz

end ArtinGaloisProofs.a12_as
