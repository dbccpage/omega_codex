import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.WittVectorMaps

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharP E p] [IsAlgClosed E]

theorem frobenius_iterate_teichmuller (a : ultrametricClosedUnitBallSubring E) (n : ℕ) :
    (WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E)^[n] (WittVector.teichmuller p a) =
      WittVector.teichmuller p (a ^ (p ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, pow_succ, pow_mul]

theorem exists_eq_teichmuller_add_prime_mul (x : WittVectorUnitBall p E) :
    ∃ x' : WittVectorUnitBall p E, x = WittVector.teichmuller p (x.coeff 0) + (p : WittVectorUnitBall p E) * x' := by
  set d := x - WittVector.teichmuller p (x.coeff 0) with hd
  have h0 : d.coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := ultrametricClosedUnitBallSubring E)) x
      (WittVector.teichmuller p (x.coeff 0))
    simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self] at this
    rw [hd, this]
  have hv : d = WittVector.verschiebung (d.shift 1) := by
    have := WittVector.eq_iterate_verschiebung (x := d) (n := 1) (fun i hi => by
      rw [show i = 0 by omega]; exact h0)
    simpa using this
  obtain ⟨u, hu⟩ := (frobenius_bijective_integral_witt (p := p) (E := E)).2 (d.shift 1)
  refine ⟨u, ?_⟩
  have e : d = u * (p : WittVectorUnitBall p E) := by rw [hv, ← hu, WittVector.verschiebung_frobenius]
  rw [mul_comm, ← e, hd]
  ring

theorem exists_eq_sum_teichmuller_add_prime_pow_mul (L : ℕ) : ∀ x : WittVectorUnitBall p E, ∃ (y : ℕ → ultrametricClosedUnitBallSubring E) (x' : WittVectorUnitBall p E),
    x = ∑ i ∈ Finset.range L, (p : WittVectorUnitBall p E) ^ i * WittVector.teichmuller p (y i) +
      (p : WittVectorUnitBall p E) ^ L * x' := by
  induction L with
  | zero => intro x; exact ⟨fun _ => 0, x, by simp⟩
  | succ L ih =>
    intro x
    obtain ⟨x1, hx1⟩ := exists_eq_teichmuller_add_prime_mul x
    obtain ⟨y, x', hx'⟩ := ih x1
    set c := x.coeff 0 with hc
    refine ⟨fun i => if i = 0 then c else y (i - 1), x', ?_⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, if_true, pow_zero, one_mul]
    have hs : ∑ i ∈ Finset.range L, (p : WittVectorUnitBall p E) ^ (i + 1) * WittVector.teichmuller p (y i) =
        (p : WittVectorUnitBall p E) * ∑ i ∈ Finset.range L, (p : WittVectorUnitBall p E) ^ i * WittVector.teichmuller p (y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hx1, hx']
    ring

def thetaFrobeniusIterHom (T : Tilt p K E) (n : ℕ) : WittVectorUnitBall p E →+* K :=
  T.th.comp ((WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E) ^ n)

theorem thetaFrobeniusIterHom_apply (T : Tilt p K E) (n : ℕ) (x : WittVectorUnitBall p E) : thetaFrobeniusIterHom T n x = T.thetaFrobeniusIterate n x := by
  rw [thetaFrobeniusIterHom, RingHom.comp_apply, RingHom.coe_pow]
  rfl

theorem tilt_thetaN_teichmuller (T : Tilt p K E) (n : ℕ) (y : ultrametricClosedUnitBallSubring E) :
    T.thetaFrobeniusIterate n (WittVector.teichmuller p y) = T.sharp (y : E) ^ (p ^ n) := by
  rw [Tilt.thetaFrobeniusIterate, frobenius_iterate_teichmuller, T.th_teich, SubmonoidClass.coe_pow, map_pow]

theorem norm_tilt_thetaN_le_one (T : Tilt p K E) (n : ℕ) (x : WittVectorUnitBall p E) : ‖T.thetaFrobeniusIterate n x‖ ≤ 1 :=
  T.th_le _

end

end AbsoluteGrothendieck.TiltCurvesLeaf
