import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.ThetaMaps

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]

def thetaKernelGenerator₂ (T : Tilt p K E) (j : ℕ) : WittVectorUnitBall p E :=
  ∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps (j + 1)) ^ i

theorem eps_succ_pow_prime_pow (T : Tilt p K E) (j : ℕ) : T.eps (j + 1) ^ (p ^ j) = T.eps 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_comm, pow_mul, T.eps_pow (j + 1), ih]

theorem th_xi0 (T : Tilt p K E) :
    T.th (∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 1) ^ i) = 0 := by
  rw [map_sum]
  simp_rw [map_pow, T.th_teich]
  have e0 : T.eps 1 ^ p = T.eps 0 := T.eps_pow 0
  have hz : T.sharp (T.eps 1 : E) ^ p = 1 := by
    rw [← map_pow, ← T.eps_zero, ← e0]
    push_cast
    rfl
  have hne : T.sharp (T.eps 1 : E) - 1 ≠ 0 := sub_ne_zero.2 T.eps_one
  have h := geom_sum_mul (T.sharp (T.eps 1 : E)) p
  rw [hz, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right hne

variable [CharP E p] [IsAlgClosed E]

theorem frobenius_iterate_teichmuller₂ (a : ultrametricClosedUnitBallSubring E) (n : ℕ) :
    (WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E)^[n] (WittVector.teichmuller p a) =
      WittVector.teichmuller p (a ^ (p ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, pow_succ, pow_mul]

theorem frob_xi (T : Tilt p K E) (j : ℕ) :
    (WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E)^[j] (thetaKernelGenerator₂ T j) =
      ∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 1) ^ i := by
  rw [← RingHom.coe_pow, thetaKernelGenerator₂, map_sum]
  simp_rw [map_pow, RingHom.coe_pow, frobenius_iterate_teichmuller₂, eps_succ_pow_prime_pow]

theorem tilt_thetaN_xi_eq_zero (T : Tilt p K E) (j : ℕ) : T.thetaFrobeniusIterate j (thetaKernelGenerator₂ T j) = 0 := by
  rw [Tilt.thetaFrobeniusIterate, frob_xi]
  exact th_xi0 T

theorem thetaKernelGenerator_dvd_of_theta_eq_zero (T : Tilt p K E) (j : ℕ) (x : WittVectorUnitBall p E) (hx : T.thetaFrobeniusIterate j x = 0) :
    ∃ y : WittVectorUnitBall p E, x = thetaKernelGenerator₂ T j * y := by
  obtain ⟨y0, hy0⟩ := T.th_ker ((WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E)^[j] x) hx
  obtain ⟨y, hy⟩ := ((frobenius_bijective_integral_witt (p := p) (E := E)).iterate j).2 y0
  refine ⟨y, ((frobenius_bijective_integral_witt (p := p) (E := E)).iterate j).1 ?_⟩
  rw [hy0, ← RingHom.coe_pow, map_mul, RingHom.coe_pow, frob_xi, hy]

theorem isUnit_inc_thetaKernelGenerator (T : Tilt p K E) (j : ℕ) : IsUnit (inc p E (thetaKernelGenerator₂ T j)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [inc_coeff]
  have hc : ∀ a : ultrametricClosedUnitBallSubring E, WittVector.constantCoeff (WittVector.teichmuller p a) = a :=
    fun a => WittVector.teichmuller_coeff_zero (p := p) a
  have h0 : (thetaKernelGenerator₂ T j).coeff 0 = ∑ i ∈ Finset.range p, T.eps (j + 1) ^ i := by
    show WittVector.constantCoeff (thetaKernelGenerator₂ T j) = _
    simp only [thetaKernelGenerator₂, map_sum, map_pow, hc]
  rw [h0]
  push_cast
  intro hs
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 : (T.eps (j + 1) : E) ^ p = 1 := by
    have h := geom_sum_mul (T.eps (j + 1) : E) p
    rw [hs, zero_mul] at h
    exact (sub_eq_zero.1 h.symm)
  have h2 : (T.eps (j + 1) : E) = 1 := by
    have h := sub_pow_char (R := E) (p := p) (T.eps (j + 1) : E) 1
    rw [one_pow, h1, sub_self] at h
    exact sub_eq_zero.1 ((pow_eq_zero_iff hp0).1 h)
  have h3 : (T.eps 1 : E) = 1 := by
    rw [← eps_succ_pow_prime_pow T j]
    push_cast
    rw [h2, one_pow]
  apply T.eps_one
  rw [h3, map_one]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
