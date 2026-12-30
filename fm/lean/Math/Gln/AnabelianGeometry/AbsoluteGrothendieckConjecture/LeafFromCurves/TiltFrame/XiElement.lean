import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.MuElements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]

theorem tilt_thetaN_mul (T : Tilt p K E) (n : ℕ) (a b : WittVectorUnitBall p E) :
    T.thetaFrobeniusIterate n (a * b) = T.thetaFrobeniusIterate n a * T.thetaFrobeniusIterate n b := by
  simp only [Tilt.thetaFrobeniusIterate, ← RingHom.coe_pow, map_mul]

theorem tilt_thetaN_frobenius (T : Tilt p K E) (n : ℕ) (a : WittVectorUnitBall p E) :
    T.thetaFrobeniusIterate n (WittVector.frobenius a) = T.thetaFrobeniusIterate (n + 1) a := by
  simp only [Tilt.thetaFrobeniusIterate, Function.iterate_succ_apply]

variable [CharP E p]

theorem ac_frob_teich (a : ultrametricClosedUnitBallSubring E) (n : ℕ) :
    (WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E)^[n] (WittVector.teichmuller p a) =
      WittVector.teichmuller p (a ^ (p ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, pow_succ, pow_mul]

theorem tilt_thetaN_teichmuller_eps_sub_one (T : Tilt p K E) (i n : ℕ) (hin : i ≤ n) :
    T.thetaFrobeniusIterate n (WittVector.teichmuller p (T.eps i) - 1) = 0 := by
  rw [Tilt.thetaFrobeniusIterate, ← RingHom.coe_pow, map_sub, map_one, RingHom.coe_pow, ac_frob_teich, map_sub,
    map_one, T.th_teich]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hin
  have e := ac_eps_pow T 0 i
  rw [Nat.zero_add] at e
  rw [pow_add, pow_mul, e]
  push_cast
  rw [map_pow, T.eps_zero, one_pow, sub_self]

theorem ac_th_xi (T : Tilt p K E) :
    T.th (∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 1) ^ i) = 0 := by
  rw [map_sum]
  simp_rw [map_pow, T.th_teich]
  have hz : T.sharp (T.eps 1 : E) ^ p = 1 := by
    rw [← map_pow, ← T.eps_zero, ← T.eps_pow 0]
    push_cast
    rfl
  have hne : T.sharp (T.eps 1 : E) - 1 ≠ 0 := sub_ne_zero.2 T.eps_one
  have h := geom_sum_mul (T.sharp (T.eps 1 : E)) p
  rw [hz, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right hne

theorem ac_frob_xi (T : Tilt p K E) :
    WittVector.frobenius (∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 1) ^ i) =
      ∑ i ∈ Finset.range p, (WittVector.teichmuller p (T.eps 0) : WittVectorUnitBall p E) ^ i := by
  rw [map_sum]
  simp_rw [map_pow, WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller,
    frobenius_def, T.eps_pow 0]

def ac_m (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] : Ideal (ultrametricClosedUnitBallSubring E) where
  carrier := {x | ‖(x : E)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) hx

theorem tilt_eps_zero_sub_one_mem (T : Tilt p K E) : T.eps 0 - 1 ∈ ac_m E := by
  show ‖((T.eps 0 - 1 : ultrametricClosedUnitBallSubring E) : E)‖ < 1
  have h1 : ‖(1 : E)‖ ≤ 1 := by simp
  have h2 : ‖((T.eps 0 - 1 : ultrametricClosedUnitBallSubring E) : E)‖ ≤ 1 := (T.eps 0 - 1).2
  have h := T.sharp_add 1 ((T.eps 0 - 1 : ultrametricClosedUnitBallSubring E) : E) h1 h2
  push_cast at h
  rw [add_sub_cancel, T.eps_zero, map_one, sub_self, zero_sub, norm_neg, T.sharp_norm] at h
  exact lt_of_le_of_lt h (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

theorem ac_xi_sub_p (T : Tilt p K E) (n : ℕ) :
    ‖(inc p E (∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 0) ^ i) -
      (p : WittVector p E)).coeff n‖ < 1 := by
  set w : WittVectorUnitBall p E := ∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 0) ^ i - (p : WittVectorUnitBall p E)
    with hw
  have e : inc p E (∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 0) ^ i) -
      (p : WittVector p E) = inc p E w := by rw [hw, map_sub, map_natCast]
  rw [e, ac_inc_coeff]
  have h0 : WittVector.map (Ideal.Quotient.mk (ac_m E)) w = 0 := by
    have e1 : Ideal.Quotient.mk (ac_m E) (T.eps 0) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (ac_m E)), Ideal.Quotient.eq]
      exact tilt_eps_zero_sub_one_mem T
    rw [hw, map_sub, map_natCast, map_sum]
    simp_rw [map_pow, WittVector.map_teichmuller, e1, map_one, one_pow]
    simp
  have h1 := congrArg (fun x => WittVector.coeff x n) h0
  simp only [WittVector.map_coeff, WittVector.zero_coeff] at h1
  exact (Ideal.Quotient.eq_zero_iff_mem.1 h1 : _)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
