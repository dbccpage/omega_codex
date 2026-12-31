import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.WittVectorMaps

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]

def thetaFrobeniusPowHom (T : Tilt p K E) (n : ℕ) : WittVectorUnitBall p E →+* K :=
  T.th.comp ((WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E) ^ n)

theorem thetaFrobeniusPowHom_apply (T : Tilt p K E) (n : ℕ) (x : WittVectorUnitBall p E) : thetaFrobeniusPowHom T n x = T.thetaFrobeniusIterate n x := by
  simp [thetaFrobeniusPowHom, Tilt.thetaFrobeniusIterate, RingHom.coe_pow]

def thetaFrobeniusPowIntegral (T : Tilt p K E) (n : ℕ) : WittVectorUnitBall p E →+* ultrametricClosedUnitBallSubring K :=
  (thetaFrobeniusPowHom T n).codRestrict (ultrametricClosedUnitBallSubring K) (fun x => by
    rw [mem_closedUnitBallSubring_iff_norm_le_one, thetaFrobeniusPowHom_apply]; exact T.th_le _)

theorem thO_coe (T : Tilt p K E) (n : ℕ) (x : WittVectorUnitBall p E) :
    ((thetaFrobeniusPowIntegral T n x : ultrametricClosedUnitBallSubring K) : K) = T.thetaFrobeniusIterate n x := thetaFrobeniusPowHom_apply T n x

variable [CharP E p] [IsAlgClosed E]

theorem thO_onto (T : Tilt p K E) (n : ℕ) (y : ultrametricClosedUnitBallSubring K) : ∃ x : WittVectorUnitBall p E, thetaFrobeniusPowIntegral T n x = y := by
  obtain ⟨x0, hx0⟩ := T.th_onto (y : K) y.2
  obtain ⟨x, hx⟩ := ((frobenius_bijective_integral_witt (p := p) (E := E)).iterate n).2 x0
  refine ⟨x, Subtype.ext ?_⟩
  rw [thO_coe, Tilt.thetaFrobeniusIterate, hx, hx0]

theorem isUnit_of_th (T : Tilt p K E) (x : WittVectorUnitBall p E) (hx : ‖T.th x‖ = 1) : IsUnit x := by
  apply wittVector_isUnit_of_isUnit_coeff_zero
  set c := x.coeff 0 with hc
  have hm : x - WittVector.teichmuller p c ∈ Ideal.span {(p : WittVectorUnitBall p E)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    show WittVector.constantCoeff (x - WittVector.teichmuller p c) = 0
    rw [map_sub]
    show x.coeff 0 - (WittVector.teichmuller p c).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, hc, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hm
  have hx' : x = WittVector.teichmuller p c + z * p := by rw [hz]; ring
  have hth : T.th x = T.sharp (c : E) + T.th z * p := by
    rw [hx', map_add, map_mul, map_natCast, T.th_teich]
  have hpz : ‖T.th z * p‖ < 1 := by
    rw [norm_mul, T.norm_p]
    have h1 : ‖T.th z‖ ≤ 1 := T.th_le z
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    calc ‖T.th z‖ * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact h2
  have hs : 1 ≤ ‖(c : E)‖ := by
    rw [← T.sharp_norm]
    by_contra hlt
    push Not at hlt
    have := (IsUltrametricDist.norm_add_le_max (T.sharp (c : E)) (T.th z * p))
    rw [← hth, hx] at this
    exact absurd this (not_le.2 (max_lt hlt hpz))
  have h1 : ‖(c : E)‖ = 1 := le_antisymm c.2 hs
  have hne : (c : E) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hmem : (c : E)⁻¹ ∈ ultrametricClosedUnitBallSubring E := by rw [mem_closedUnitBallSubring_iff_norm_le_one, norm_inv, h1, inv_one]
  exact IsUnit.of_mul_eq_one (⟨(c : E)⁻¹, hmem⟩ : ultrametricClosedUnitBallSubring E) (Subtype.ext (mul_inv_cancel₀ hne))

theorem isUnit_of_norm_tilt_thetaN_eq_one (T : Tilt p K E) (n : ℕ) (x : WittVectorUnitBall p E) (hx : ‖T.thetaFrobeniusIterate n x‖ = 1) :
    IsUnit x :=
  isUnit_of_frob x n (isUnit_of_th T _ hx)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
