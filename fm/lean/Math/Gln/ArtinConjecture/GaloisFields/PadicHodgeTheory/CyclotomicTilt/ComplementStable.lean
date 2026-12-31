import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.PolynomialOrthogonality
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltValuation
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem nat_unit {e : ℕ} (he : ¬ p ∣ e) : IsUnit (e : ℤ_[p]) := by
  refine unit_of_not_dvd fun hd => he ?_
  have h1 : ‖((e : ℤ) : ℤ_[p])‖ < 1 := by push_cast; exact (PadicInt.norm_lt_one_iff_dvd _).2 hd
  rw [PadicInt.norm_int_lt_one_iff_dvd] at h1
  exact_mod_cast h1

theorem chi_unit (g : Γ p) : IsUnit (chi g) := by unfold chi; exact Units.isUnit _

theorem appr_eq (x : ℤ_[p]) (n : ℕ) : ∃ w : ℤ_[p], x = (PadicInt.appr x n : ℤ_[p]) + (p : ℤ_[p]) ^ n * w := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
  exact ⟨w, by rw [← hw]; ring⟩

theorem approxE {x : ℤ_[p]} (hx : IsUnit x) (n : ℕ) : ∃ (E : ℕ) (w : ℤ_[p]), ¬ p ∣ E ∧ x = (E : ℤ_[p]) + (p : ℤ_[p]) ^ (n + 1) * w := by
  obtain ⟨w, hw⟩ := appr_eq x (n + 1)
  refine ⟨PadicInt.appr x (n + 1), w, fun hd => not_dvd_of_unit hx ?_, hw⟩
  rw [hw]
  refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _)
  exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hd

theorem Z_pi_pow {z : Fl p} {ω : ℤ_[p]} (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) (n : ℕ) :
    Z ω (n : ℚ_[p]) = (1 + piT z) ^ n := by
  rw [show (n : ℚ_[p]) = (n : ℚ_[p]) * 1 by ring, Z_natCast_mul, Z_one hω]; unfold piT; ring_nf

theorem σF_ev (g : Γ p) (z : Fl p) (P : (ZMod p)[X]) : σF g (ev z P) = P.eval₂ io (σF g (piT z)) := by
  show σF g (P.eval₂ io (piT z)) = _
  rw [hom_eval₂, RingHom.ext_zmod ((σF g).comp io) io]

theorem ev_comp (z : Fl p) (P Q : (ZMod p)[X]) : ev z (P.comp Q) = P.eval₂ io (ev z Q) := by
  show (P.comp Q).eval₂ io (piT z) = _
  rw [eval₂_comp]; rfl

theorem σ_term {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1)
    (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) (g : Γ p) {j e : ℕ} (he : IsExp (p := p) (j, e))
    (P : (ZMod p)[X]) (N : ℕ) : ∃ w, IsFiniteZetaPolynomialSum z w ∧ piT z ^ N ∣ σF g (zr z j ^ e * ev z P) - w := by
  obtain ⟨hj, he0, hel, hep⟩ := he
  obtain ⟨E, w0, hE, hχ⟩ := approxE (chi_unit g) (j + N)
  have hpN : piT z ^ N ∣ piT z ^ p ^ N := pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le
  have hp0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have h1 : piT z ^ N ∣ σF g (zr z j ^ e) - zr z j ^ (E * e) := by
    rw [zr_eq_Z_inv_pow hω, map_pow, σF_Z, ← Z_natCast_mul, ← Z_natCast_mul]
    have hq : (e : ℚ_[p]) * ((chi g : ℚ_[p]) * ((p : ℚ_[p]) ^ j)⁻¹) =
        ((E * e : ℕ) : ℚ_[p]) * ((p : ℚ_[p]) ^ j)⁻¹ + (p : ℚ_[p]) ^ N * (((e * p * w0 : ℤ_[p])) : ℚ_[p]) := by
      rw [hχ]; push_cast; field_simp; ring
    rw [hq]
    exact hpN.trans (Z_near hz hω1 _ N _)
  have h2 : piT z ^ N ∣ σF g (piT z) - ev z ((1 + X) ^ E - 1) := by
    have e2 : ev z ((1 + X) ^ E - 1) = Z ω (E : ℚ_[p]) - 1 := by
      rw [Z_pi_pow hω, map_sub, map_pow, map_add, map_one, ev_X]
    rw [e2, show σF g (piT z) = Z ω ((chi g : ℚ_[p]) * 1) - 1 by rw [pi_eq hω, map_sub, map_one, σF_Z],
      sub_sub_sub_cancel_right]
    have hq : (chi g : ℚ_[p]) * 1 = (E : ℚ_[p]) + (p : ℚ_[p]) ^ N * (((p ^ (j + 1) * w0 : ℤ_[p])) : ℚ_[p]) := by
      rw [hχ]; push_cast; ring
    rw [hq]
    exact hpN.trans (Z_near hz hω1 _ N _)
  have h3 : piT z ^ N ∣ σF g (ev z P) - ev z (P.comp ((1 + X) ^ E - 1)) := by
    rw [σF_ev, ev_comp]
    have := sub_dvd_eval_sub (σF g (piT z)) (ev z ((1 + X) ^ E - 1)) (P.map io)
    rw [eval_map, eval_map] at this
    exact h2.trans this
  have hdm := Nat.div_add_mod (E * e) (p ^ j)
  set q := E * e / p ^ j
  set r := E * e % p ^ j
  have hr : IsExp (p := p) (j, r) := by
    have hpr : ¬ p ∣ r := by
      intro hd
      have h4 : p ∣ E * e := by
        rw [← hdm]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) hd
      rcases (Nat.Prime.dvd_mul hp.out).1 h4 with h | h
      · exact hE h
      · exact hep h
    refine ⟨hj, Nat.pos_of_ne_zero fun h0 => hpr (by rw [show r = 0 from h0]; exact dvd_zero p), Nat.mod_lt _ (pow_pos hp.out.pos _), hpr⟩
  refine ⟨zr z j ^ r * ev z ((1 + X) ^ q * P.comp ((1 + X) ^ E - 1)), finV'_single hr _, ?_⟩
  have e5 : zr z j ^ r * ev z ((1 + X) ^ q * P.comp ((1 + X) ^ E - 1)) =
      zr z j ^ (E * e) * ev z (P.comp ((1 + X) ^ E - 1)) := by
    rw [map_mul, map_pow, map_add, map_one, ev_X, ← hdm, pow_add, pow_mul, zetaRoot_pow_pow_eq]
    unfold piT; ring
  rw [e5, map_mul]
  have e6 : σF g (zr z j ^ e) * σF g (ev z P) - zr z j ^ (E * e) * ev z (P.comp ((1 + X) ^ E - 1)) =
      (σF g (zr z j ^ e) - zr z j ^ (E * e)) * σF g (ev z P) +
        zr z j ^ (E * e) * (σF g (ev z P) - ev z (P.comp ((1 + X) ^ E - 1))) := by ring
  rw [e6]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h3 _)

theorem inV'_σF {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1)
    (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) (g : Γ p) {x : Fl p} (hx : MemFractionalPowerSpan z x) : MemFractionalPowerSpan z (σF g x) := by
  refine inV'_iff.2 fun N => ?_
  obtain ⟨w, ⟨S, v, hv, rfl⟩, hN⟩ := inV'_iff.1 hx N
  choose W hW hWd using fun je : ℕ × ℕ => fun (h : IsExp (p := p) je) =>
    σ_term hz hω1 hω g (j := je.1) (e := je.2) h (v je) N
  refine ⟨∑ je ∈ S.attach, W je.1 (hv je.1 je.2), finV'_sum _ _ fun je _ => hW _ _, ?_⟩
  have e : σF g x - ∑ je ∈ S.attach, W je.1 (hv je.1 je.2) =
      σF g (x - ∑ je ∈ S, zr z je.1 ^ je.2 * ev z (v je)) +
        ∑ je ∈ S.attach, (σF g (zr z je.1.1 ^ je.1.2 * ev z (v je.1)) - W je.1 (hv je.1 je.2)) := by
    rw [map_sub, map_sum, ← Finset.sum_attach S (fun je => σF g (zr z je.1 ^ je.2 * ev z (v je))),
      Finset.sum_sub_distrib]
    ring
  rw [e]
  exact dvd_add (ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF hN) (Finset.dvd_sum fun je _ => hWd _ _)

end
end ArtinGaloisProofs.CyclotomicTiltValuation
