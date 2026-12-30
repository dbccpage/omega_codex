import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Tilt.Theta

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 WittVector Ideal

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [hK : Fact (‖(p : K)‖ = (p : ℝ)⁻¹)] [IsAlgClosed K]

theorem tilt_rootsOfUnity_condition_holds : unitBallRingProperties K p := unitBallRingProperties_holds K p

theorem exists_epsilon_ker_fontaineTheta_eq_span :
    (af1_NoPTorsion (ultrametricClosedUnitBallSubring K) p ∧ isSemiperfectModP (ultrametricClosedUnitBallSubring K) p ∧
      IsDomain (PreTilt (ultrametricClosedUnitBallSubring K) p)) ∧
    (∃ ε : PreTilt (ultrametricClosedUnitBallSubring K) p, ε.untilt = 1 ∧ (tiltPthRoot p ε).untilt ≠ 1) ∧
    ∀ ε : PreTilt (ultrametricClosedUnitBallSubring K) p, ε.untilt = 1 → (tiltPthRoot p ε).untilt ≠ 1 →
      (tiltPthRoot p ε).untilt - 1 ∈ nonZeroDivisors (ultrametricClosedUnitBallSubring K) ∧
      (af1_omega p ε).coeff 0 ∈ nonZeroDivisors (PreTilt (ultrametricClosedUnitBallSubring K) p) ∧
      (∀ x : PreTilt (ultrametricClosedUnitBallSubring K) p, PreTilt.coeff 0 x = 0 → ∃ y, x = (af1_omega p ε).coeff 0 * y) ∧
      af1_IsKerGen (ultrametricClosedUnitBallSubring K) p (af1_omega p ε) ∧
      RingHom.ker (fontaineTheta (ultrametricClosedUnitBallSubring K) p) = span {af1_omega p ε} ∧
      teichmuller p ε - 1 = af1_omega p ε * (teichmuller p (tiltPthRoot p ε) - 1) := by
  obtain ⟨_, h2⟩ := tilt_rootsOfUnity_condition_holds p K (norm_prime_pos_untilt p K) (norm_prime_lt_one_untilt p K)
  exact @h2 (factNotIsUnitPClosedUnitBall p K) (instIsAdicCompleteClosedUnitBall p K)

def tiltEpsilon : unitBallPreTilt p K := Classical.choose (exists_epsilon_ker_fontaineTheta_eq_span p K).2.1

theorem e0_spec : (tiltEpsilon p K).untilt = 1 ∧ (tiltPthRoot p (tiltEpsilon p K)).untilt ≠ 1 :=
  Classical.choose_spec (exists_epsilon_ker_fontaineTheta_eq_span p K).2.1

def tiltEpsilonRoot (j : ℕ) : unitBallPreTilt p K := ((frobeniusEquiv (unitBallPreTilt p K) p).symm)^[j] (tiltEpsilon p K)

def tiltEpsilonRootUnitBall (j : ℕ) : ultrametricClosedUnitBallSubring (tiltFractionField₂ p K) := preTiltEquivUnitBall p K (tiltEpsilonRoot p K j)

variable {p K}

theorem tiltEpsilonRootUnitBall_succ_pow (j : ℕ) : tiltEpsilonRootUnitBall p K (j + 1) ^ p = tiltEpsilonRootUnitBall p K j := by
  rw [tiltEpsilonRootUnitBall, tiltEpsilonRootUnitBall, ← map_pow, tiltEpsilonRoot, Function.iterate_succ_apply', ← frobenius_def,
    frobenius_apply_frobeniusEquiv_symm]
  rfl

theorem tiltSharp_epsilonRoot_zero : tiltSharp p K (tiltEpsilonRootUnitBall p K 0 : tiltFractionField₂ p K) = 1 := by
  rw [tiltEpsilonRootUnitBall, coe_preTiltEquivUnitBall, tiltSharp_preTiltInclusion, untiltToField_apply]
  show ((tiltEpsilon p K).untilt : K) = 1
  rw [(e0_spec p K).1]; rfl

theorem tiltSharp_epsilonRoot_one_ne_one : tiltSharp p K (tiltEpsilonRootUnitBall p K 1 : tiltFractionField₂ p K) ≠ 1 := by
  rw [tiltEpsilonRootUnitBall, coe_preTiltEquivUnitBall, tiltSharp_preTiltInclusion, untiltToField_apply]
  intro h
  exact (e0_spec p K).2 (Subtype.ext h)

theorem omega_map : WittVector.map (preTiltEquivUnitBall p K).toRingHom (af1_omega p (tiltEpsilon p K)) =
    ∑ i ∈ Finset.range p, teichmuller p (tiltEpsilonRootUnitBall p K 1) ^ i := by
  rw [af1_omega, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, WittVector.map_teichmuller]
  rfl

theorem sum_teichmuller_pow_dvd_of_tiltTheta_eq_zero (x : WittVectorUnitBall p (tiltFractionField₂ p K)) (hx : tiltTheta p K x = 0) :
    ∃ y : WittVectorUnitBall p (tiltFractionField₂ p K), x = (∑ i ∈ Finset.range p, teichmuller p (tiltEpsilonRootUnitBall p K 1) ^ i) * y := by
  have h0 : fontaineTheta (ultrametricClosedUnitBallSubring K) p (WittVector.map (preTiltEquivUnitBall p K).symm.toRingHom x) = 0 :=
    Subtype.ext (by rw [← tiltTheta_apply, hx]; rfl)
  have hk := ((exists_epsilon_ker_fontaineTheta_eq_span p K).2.2 _ (e0_spec p K).1 (e0_spec p K).2).2.2.2.2.1
  have hm : WittVector.map (preTiltEquivUnitBall p K).symm.toRingHom x ∈ span {af1_omega p (tiltEpsilon p K)} := by
    rw [← hk]; exact h0
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
  refine ⟨WittVector.map (preTiltEquivUnitBall p K).toRingHom c, ?_⟩
  rw [← omega_map, mul_comm, ← map_mul, hc, wittVector_map_tiltIso_map_symm]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
