import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.ComplementStable
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.StableBasis
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial ArtinGaloisProofs.CyclotomicTiltValuation
namespace ArtinGaloisProofs.stab178
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem X_pow_dvd {z : Fl p} (hz : IsZeta z) : ∀ (N : ℕ) (P : (ZMod p)[X]), piT z ^ N ∣ ev z P → X ^ N ∣ P := by
  intro N
  induction N with
  | zero => intro P _; simp
  | succ N ih =>
    intro P h
    have e : ev z P = piT z * ev z P.divX + ArtinGaloisProofs.CyclotomicTiltValuation.io (P.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add P]
      rw [map_add, map_mul, ev_X, ev_C]
    have h1 : piT z ∣ ArtinGaloisProofs.CyclotomicTiltValuation.io (P.coeff 0) := by
      have h2 : piT z ∣ ev z P := (dvd_pow_self _ N.succ_ne_zero).trans h
      rw [e] at h2
      exact (dvd_add_right (dvd_mul_right _ _)).1 h2
    have h0 : (ArtinGaloisProofs.CyclotomicTiltValuation.io (P.coeff 0) : Fl p) = 0 := by
      rw [ArtinGaloisProofs.CyclotomicTiltValuation.zmodToTilt_eq_val] at h1 ⊢
      exact ArtinGaloisProofs.CyclotomicTiltDivisibility.natCast_eq_zero_of_pi_dvd hz _ h1
    have hc : P.coeff 0 = 0 := (ArtinGaloisProofs.CyclotomicTiltValuation.io (p := p)).injective (h0.trans (map_zero ArtinGaloisProofs.CyclotomicTiltValuation.io).symm)
    rw [e, h0, add_zero, pow_succ'] at h
    have h3 := ih _ ((mul_dvd_mul_iff_left (ArtinGaloisProofs.CyclotomicTiltDivisibility.pi_ne_zero hz)).1 h)
    rw [← X_mul_divX_add P, hc, C_0, add_zero, pow_succ']
    exact mul_dvd_mul_left X h3

theorem inV_of_approx {z x : Fl p} (hz : IsZeta z)
    (h : ∀ N, ∃ P : (ZMod p)[X], piT z ^ N ∣ x - ev z P) : InV z x := by
  choose P hP using h
  refine ⟨fun n => ((P (n + 1)).coeff n).val, fun N => ?_⟩
  set Q : (ZMod p)[X] := ∑ n ∈ Finset.range N, C ((P (n + 1)).coeff n) * X ^ n with hQ
  have e : ev z Q = ∑ n ∈ Finset.range N, ((((P (n + 1)).coeff n).val : ℕ) : Fl p) * piT z ^ n := by
    rw [hQ, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, ev_C, ev_X, zmodToTilt_eq_val]
  have h1 : X ^ N ∣ P N - Q := by
    rw [X_pow_dvd_iff]
    intro d hd
    have h2 : X ^ (d + 1) ∣ P N - P (d + 1) := by
      refine X_pow_dvd hz _ _ ?_
      rw [map_sub, show ev z (P N) - ev z (P (d + 1)) = (x - ev z (P (d + 1))) - (x - ev z (P N)) by ring]
      exact dvd_sub (hP _) ((pow_dvd_pow _ (by omega : d + 1 ≤ N)).trans (hP N))
    have h3 := X_pow_dvd_iff.1 h2 d (by omega)
    rw [coeff_sub] at h3 ⊢
    rw [hQ, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simpa [hd] using h3
  obtain ⟨R, hR⟩ := h1
  rw [← e, show x - ev z Q = (x - ev z (P N)) + ev z (P N - Q) by rw [map_sub]; ring, hR, map_mul, map_pow, ev_X]
  exact dvd_add (hP N) (dvd_mul_right _ _)

theorem σF_pi {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1)
    (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) (g : Γ p) (N : ℕ) :
    ∃ E : ℕ, piT z ^ N ∣ σF g (piT z) - ev z ((1 + X) ^ E - 1) := by
  obtain ⟨E, w0, -, hχ⟩ := approxE (chi_unit g) N
  refine ⟨E, ?_⟩
  have hpN : piT z ^ N ∣ piT z ^ p ^ N := pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le
  have e2 : ev z ((1 + X) ^ E - 1) = Z ω (E : ℚ_[p]) - 1 := by
    rw [Z_pi_pow hω, map_sub, map_pow, map_add, map_one, ev_X]
  rw [e2, show σF g (piT z) = Z ω ((chi g : ℚ_[p]) * 1) - 1 by rw [pi_eq hω, map_sub, map_one, σF_Z],
    sub_sub_sub_cancel_right]
  have hq : (chi g : ℚ_[p]) * 1 = (E : ℚ_[p]) + (p : ℚ_[p]) ^ N * (((p * w0 : ℤ_[p])) : ℚ_[p]) := by
    rw [hχ]; push_cast; ring
  rw [hq]
  exact hpN.trans (Z_near hz hω1 _ N _)

theorem inV_galoisAction {z : Fl p} (hz : IsZeta z) (g : Γ p) {x : Fl p} (hx : InV z x) : InV z (σF g x) := by
  obtain ⟨ω, hω1, hω⟩ := ArtinGaloisProofs.CyclotomicTiltDivisibility.exists_Z hz
  refine inV_of_approx hz fun N => ?_
  obtain ⟨P, hP⟩ := trunc hx N
  obtain ⟨E, hE⟩ := σF_pi hz hω1 hω g N
  refine ⟨P.comp ((1 + X) ^ E - 1), ?_⟩
  have h2 := sub_dvd_eval_sub (σF g (piT z)) (ev z ((1 + X) ^ E - 1)) (P.map ArtinGaloisProofs.CyclotomicTiltValuation.io)
  rw [eval_map, eval_map, ← σF_ev, ← ev_comp] at h2
  rw [show σF g x - ev z (P.comp ((1 + X) ^ E - 1)) =
    σF g (x - ev z P) + (σF g (ev z P) - ev z (P.comp ((1 + X) ^ E - 1))) by rw [map_sub]; ring]
  exact dvd_add (ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF hP) (hE.trans h2)

end
end ArtinGaloisProofs.stab178

theorem ArtinGalois.PadicHodgeTateDualityStatements.stab178C_holds : ArtinGalois.PadicHodgeTateDualityStatements.Stab178C := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.Stab178C
  intro q _
  unfold ArtinGalois.CyclotomicTiltDescent.Stab178
  intro z hz g x
  obtain ⟨ω, hω1, hω⟩ := ArtinGaloisProofs.CyclotomicTiltDivisibility.exists_Z hz
  exact ⟨fun h => ArtinGaloisProofs.stab178.inV_galoisAction hz g h, fun h => ArtinGaloisProofs.CyclotomicTiltValuation.inV'_σF hz hω1 hω g h⟩
