import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AW ArtinGalois.AW.Places

theorem summable_norm_rpow_neg {B : Places} (h : B.HasBoundedNormMultiplicity) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : B.P => ((nm p : ℕ) : ℝ) ^ (-σ)) := by
  obtain ⟨-, M, hM⟩ := h
  have hs : Summable (fun m : ℕ => ((m : ℝ) ^ (-σ))) := Real.summable_nat_rpow.2 (by linarith)
  refine summable_of_sum_le (c := M * ∑' m : ℕ, (m : ℝ) ^ (-σ)) (fun p => by positivity) fun u => ?_
  calc ∑ p ∈ u, ((nm p : ℕ) : ℝ) ^ (-σ)
        = ∑ m ∈ u.image nm, ∑ p ∈ u.filter (fun p => nm p = m), ((nm p : ℕ) : ℝ) ^ (-σ) :=
          (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
    _ = ∑ m ∈ u.image nm, ((u.filter (fun p => nm p = m)).card : ℝ) * ((m : ℝ) ^ (-σ)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => (m : ℝ) ^ (-σ)) (fun p hp => by rw [(Finset.mem_filter.1 hp).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ u.image nm, (M : ℝ) * ((m : ℝ) ^ (-σ)) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : (u.filter (fun p => nm p = m)).card ≤ {p : B.P | nm p = m}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (fun p hp => by simp only [Finset.coe_filter] at hp; exact hp.2) (hM m).1
        exact_mod_cast hc.trans (hM m).2
    _ = M * ∑ m ∈ u.image nm, (m : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ M * ∑' m : ℕ, (m : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun m _ => by positivity)) (by positivity)

theorem placeNorm_pos₃ {B : Places} (h : B.HasBoundedNormMultiplicity) (p : B.P) : 0 < nm p := by
  unfold nm; exact pow_pos (lt_of_lt_of_le (by norm_num) (h.1 _)) _


theorem norm_sh_le {B : Places} (h : B.HasBoundedNormMultiplicity) (a : B.P → ℂ) (K θ : ℝ) (ha : ∀ p, ‖a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ))
    (u : ℂ) (hu : 1 ≤ u.re) (p : B.P) : ‖sh a u p‖ ≤ max K 0 * ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := by
  have hn := placeNorm_pos₃ h p
  have hn1 : (1 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast hn
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  have h1 : ((nm p : ℕ) : ℝ) ^ (-u.re) ≤ ((nm p : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : ‖a p‖ ≤ max K 0 * ((nm p : ℕ) : ℝ) ^ (-θ) :=
    (ha p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc ‖a p‖ * ((nm p : ℕ) : ℝ) ^ (-u.re) ≤ (max K 0 * ((nm p : ℕ) : ℝ) ^ (-θ)) * ((nm p : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = max K 0 * ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; ring_nf

theorem abs_gen {B : Base} (hax : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (K θ : ℝ) (hθ : 0 < θ)
    (ha : ∀ p, ‖a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ)) (c : ℤˣ) :
    ∃ C : ℝ, ∀ u : ℂ, 1 ≤ u.re → ‖ArtinGalois.AsaiFamilyMasses.Apm c (sh a u)‖ ≤ C := by
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hS := summable_norm_rpow_neg hax (σ := 1 + θ) (by linarith)
  set S0 := ∑' p : B.P, ((nm p : ℕ) : ℝ) ^ (-(1 + θ))
  refine ⟨Real.exp (K' * S0 + (K' ^ 2 * S0) / 2), fun u hu => ?_⟩
  have hb := norm_sh_le hax a K θ ha u hu
  have hb1 : ∀ p, ‖mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ ≤ K' * ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := by
    intro p
    have hmu : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
    have hd : (1 : ℝ) ≤ Real.sqrt (deg p) := by
      rw [Real.one_le_sqrt]; exact_mod_cast p.1.2.2.pos
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖mu p‖ * ‖sh a u p‖ / Real.sqrt (deg p) ≤ ‖mu p‖ * ‖sh a u p‖ := div_le_self (by positivity) hd
      _ ≤ 1 * ‖sh a u p‖ := mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hb p
  have hb2 : ∀ p, ‖sh a u p * sh a u (bar p)‖ ≤ K' ^ 2 * ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := by
    intro p
    have hn1 : (1 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast placeNorm_pos₃ hax p
    have hq : ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have h0 : 0 ≤ ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := by positivity
    have hn1' : (1 : ℝ) ≤ (nm (bar p) : ℝ) := by exact_mod_cast placeNorm_pos₃ hax (bar p)
    have hq' : ((nm (bar p) : ℕ) : ℝ) ^ (-(1 + θ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
    have hbb : ‖sh a u (bar p)‖ ≤ K' * 1 := (hb (bar p)).trans (mul_le_mul_of_nonneg_left hq' hK'0)
    rw [norm_mul]
    calc ‖sh a u p‖ * ‖sh a u (bar p)‖ ≤ (K' * ((nm p : ℕ) : ℝ) ^ (-(1 + θ))) * (K' * 1) :=
          mul_le_mul (hb p) hbb (norm_nonneg _) (by positivity)
      _ = K' ^ 2 * ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := by ring
  have hs1 : Summable (fun p => K' * ((nm p : ℕ) : ℝ) ^ (-(1 + θ))) := hS.mul_left _
  have hs2 : Summable (fun p => K' ^ 2 * ((nm p : ℕ) : ℝ) ^ (-(1 + θ))) := hS.mul_left _
  have t1 : ‖∑' p, mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ ≤ K' * S0 := by
    have hsn : Summable (fun p => ‖mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖) := hs1.of_nonneg_of_le (fun _ => norm_nonneg _) hb1
    calc _ ≤ ∑' p, ‖mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' p, K' * ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := hsn.tsum_le_tsum hb1 hs1
      _ = K' * S0 := tsum_mul_left
  have t2 : ‖pr (sh a u) (sh a u)‖ ≤ K' ^ 2 * S0 := by
    unfold pr
    have hsn : Summable (fun p => ‖sh a u p * sh a u (bar p)‖) := hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hb2
    calc _ ≤ ∑' p, ‖sh a u p * sh a u (bar p)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' p, K' ^ 2 * ((nm p : ℕ) : ℝ) ^ (-(1 + θ)) := hsn.tsum_le_tsum hb2 hs2
      _ = K' ^ 2 * S0 := tsum_mul_left
  unfold ArtinGalois.AsaiFamilyMasses.Apm
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  set w := ((c : ℤ) : ℂ) * ∑' p, mu p * sh a u p / (Real.sqrt (deg p) : ℂ) + pr (sh a u) (sh a u) / 2
  have hc : ‖((c : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or c with h | h <;> simp [h]
  calc w.re ≤ ‖w‖ := Complex.re_le_norm w
    _ ≤ ‖((c : ℤ) : ℂ) * ∑' p, mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ + ‖pr (sh a u) (sh a u) / 2‖ := norm_add_le _ _
    _ = ‖∑' p, mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ + ‖pr (sh a u) (sh a u)‖ / 2 := by
        rw [norm_mul, hc, one_mul, norm_div]; norm_num
    _ ≤ K' * S0 + (K' ^ 2 * S0) / 2 := by linarith

end ArtinGaloisProofs.a12_as
