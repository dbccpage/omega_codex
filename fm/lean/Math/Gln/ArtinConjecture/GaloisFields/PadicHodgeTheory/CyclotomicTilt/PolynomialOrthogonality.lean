import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.ComplementSubspace
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltValuation
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem zetaRoot_pow_pow_eq (z : Fl p) (J : ℕ) : zr z J ^ p ^ J = z := by
  have := (iterateFrobeniusEquiv (Fl p) p J).apply_symm_apply z
  rwa [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this

theorem tau_pow (z : Fl p) (J : ℕ) : (zr z J - 1) ^ p ^ J = piT z := by
  rw [sub_pow_char_pow, zetaRoot_pow_pow_eq, one_pow]; rfl

theorem not_pi_dvd_one {z : Fl p} (hz : IsZeta z) : ¬ piT z ∣ 1 := by
  intro h
  rw [tilt_dvd_iff_nF_le, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_pi_eq_rho hz, nF_one'] at h
  exact absurd h (not_le.2 rho_lt)

theorem eq_zero_of_zr_sub_one_dvd_io {z : Fl p} (hz : IsZeta z) (J : ℕ) {c : ZMod p} (h : zr z J - 1 ∣ io c) : c = 0 := by
  by_contra hc
  have h3 : io c * io c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have h4 : zr z J - 1 ∣ 1 := (dvd_mul_of_dvd_left h (io c⁻¹)).trans (dvd_of_eq h3)
  apply not_pi_dvd_one hz
  have := pow_dvd_pow_of_dvd h4 (p ^ J)
  rwa [one_pow, tau_pow] at this

theorem level_zero {z : Fl p} (hz : IsZeta z) (J : ℕ) (P : (ZMod p)[X]) (hdeg : P.natDegree < p ^ J)
    (h : piT z ∣ P.eval₂ io (zr z J)) : P = 0 := by
  by_contra hP
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 1
  set r := P.rootMultiplicity 1 with hr
  have hrle : r < p ^ J := by
    have h1 : ((X - C (1 : ZMod p)) ^ r).natDegree ≤ P.natDegree :=
      natDegree_le_of_dvd (hPQ ▸ dvd_mul_right _ _) hP
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    omega
  set τ := zr z J - 1 with hτ
  have hτ0 : τ ≠ 0 := by
    intro h0
    have := tau_pow z J
    rw [← hτ, h0, zero_pow (pow_ne_zero _ hp.out.ne_zero)] at this
    exact ArtinGaloisProofs.CyclotomicTiltDivisibility.pi_ne_zero hz this.symm
  have he : P.eval₂ io (zr z J) = τ ^ r * Q.eval₂ io (zr z J) := by
    conv_lhs => rw [hPQ]
    rw [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_one]
  rw [he, ← tau_pow z J, ← hτ] at h
  obtain ⟨s, hs⟩ : ∃ s, p ^ J = r + (s + 1) := ⟨p ^ J - r - 1, by omega⟩
  rw [hs, pow_add] at h
  have h2 : τ ^ (s + 1) ∣ Q.eval₂ io (zr z J) := (mul_dvd_mul_iff_left (pow_ne_zero _ hτ0)).1 h
  have h3 : τ ∣ Q.eval₂ io (zr z J) := (dvd_pow_self τ (Nat.succ_ne_zero s)).trans h2
  have h4 : τ ∣ Q.eval₂ io (zr z J) - io (Q.eval 1) := by
    have := sub_dvd_eval_sub (zr z J) 1 (Q.map io)
    rwa [eval_map, eval_map, eval₂_at_one] at this
  have h5 : τ ∣ io (Q.eval 1) := by
    have := dvd_sub h3 h4
    rwa [sub_sub_cancel] at this
  apply hQ
  rw [dvd_iff_isRoot]
  exact eq_zero_of_zr_sub_one_dvd_io hz J h5

theorem orth {z : Fl p} (hz : IsZeta z) (J : ℕ) {ι : Type} (S : Finset ι) (F : ι → ℕ)
    (hF : Set.InjOn F S) (hFlt : ∀ i ∈ S, F i < p ^ J) (A : ι → (ZMod p)[X]) :
    ∀ K : ℕ, piT z ^ K ∣ ∑ i ∈ S, zr z J ^ F i * ev z (A i) → ∀ i ∈ S, X ^ K ∣ A i := by
  classical
  intro K
  induction K with
  | zero => intro _ i _; simp
  | succ K ih =>
    intro h
    have hK := ih ((pow_dvd_pow _ (Nat.le_succ K)).trans h)
    let B : ι → (ZMod p)[X] := fun i => if hi : i ∈ S then (hK i hi).choose else 0
    have hB : ∀ i ∈ S, A i = X ^ K * B i := fun i hi => by
      simp only [B, dif_pos hi]; exact (hK i hi).choose_spec
    have e1 : ∑ i ∈ S, zr z J ^ F i * ev z (A i) = piT z ^ K * ∑ i ∈ S, zr z J ^ F i * ev z (B i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hB i hi, map_mul, map_pow, ev_X]; ring
    rw [e1, pow_succ] at h
    have h1 : piT z ∣ ∑ i ∈ S, zr z J ^ F i * ev z (B i) :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (ArtinGaloisProofs.CyclotomicTiltDivisibility.pi_ne_zero hz))).1 h
    have h2 : ∀ i, piT z ∣ ev z (B i) - io ((B i).coeff 0) := fun i => by
      have := map_dvd (ev z) (X_dvd_sub_C (p := B i))
      rwa [ev_X, map_sub, ev_C] at this
    have h3 : piT z ∣ ∑ i ∈ S, zr z J ^ F i * io ((B i).coeff 0) := by
      have e : ∑ i ∈ S, zr z J ^ F i * io ((B i).coeff 0) = ∑ i ∈ S, zr z J ^ F i * ev z (B i) -
          ∑ i ∈ S, zr z J ^ F i * (ev z (B i) - io ((B i).coeff 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [e]
      exact dvd_sub h1 (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h2 i) _)
    set Pb : (ZMod p)[X] := ∑ i ∈ S, C ((B i).coeff 0) * X ^ F i with hPb
    have e2 : Pb.eval₂ io (zr z J) = ∑ i ∈ S, zr z J ^ F i * io ((B i).coeff 0) := by
      rw [hPb, eval₂_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, mul_comm]
    have hdeg : Pb.natDegree < p ^ J := by
      have : Pb.natDegree ≤ p ^ J - 1 := by
        rw [hPb]
        refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        exact (natDegree_C_mul_X_pow_le _ _).trans (by have := hFlt i hi; omega)
      have := Nat.one_le_pow J p hp.out.pos
      omega
    have h0 := level_zero hz J Pb hdeg (e2 ▸ h3)
    intro i0 hi0
    have hc : (B i0).coeff 0 = 0 := by
      have := congrArg (fun P : (ZMod p)[X] => P.coeff (F i0)) h0
      simp only [hPb, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single i0] at this
      · simpa using this
      · intro i hi hne
        rw [if_neg]
        intro heq
        exact hne (hF hi hi0 heq.symm)
      · intro h; exact absurd hi0 h
    rw [hB i0 hi0, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 hc)

end
end ArtinGaloisProofs.CyclotomicTiltValuation
