import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.KernelGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.XiElement

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharP E p]

theorem tilt_thetaN_teichmuller_eq_sharp_pow (T : Tilt p K E) (a : ultrametricClosedUnitBallSubring E) (i : ℕ) :
    T.thetaFrobeniusIterate i (WittVector.teichmuller p a) = T.sharp (a : E) ^ (p ^ i) := by
  rw [Tilt.thetaFrobeniusIterate, ac_frob_teich, T.th_teich]
  push_cast
  rw [map_pow]

theorem tilt_thetaN_xi_eq_p_of_lt (T : Tilt p K E) {k i : ℕ} (hk : k < i) : T.thetaFrobeniusIterate i (thetaKernelGenerator₂ T k) = p := by
  have h1 : T.sharp (T.eps (k + 1) : E) ^ (p ^ i) = 1 := by
    have e := ac_eps_pow T 0 (k + 1)
    rw [Nat.zero_add] at e
    have e2 : (T.eps (k + 1) : E) ^ (p ^ (k + 1)) = (T.eps 0 : E) := by rw [← e]; push_cast; rfl
    rw [show p ^ i = p ^ (k + 1) * p ^ (i - (k + 1)) by rw [← pow_add]; congr 1; omega, pow_mul,
      ← map_pow, e2, T.eps_zero, one_pow]
  rw [← thetaFrobeniusPowHom_apply, thetaKernelGenerator₂, map_sum]
  simp_rw [map_pow, thetaFrobeniusPowHom_apply, tilt_thetaN_teichmuller_eq_sharp_pow, h1, one_pow]
  simp

def thetaKernelGeneratorProd (T : Tilt p K E) (l : ℕ) : WittVectorUnitBall p E := ∏ k ∈ Finset.range l, thetaKernelGenerator₂ T k

variable [IsAlgClosed E]

theorem tilt_thetaN_xiProd (T : Tilt p K E) (i l : ℕ) :
    T.thetaFrobeniusIterate i (thetaKernelGeneratorProd T l) = if l ≤ i then (p : K) ^ l else 0 := by
  rw [← thetaFrobeniusPowHom_apply, thetaKernelGeneratorProd, map_prod]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun k hk => by
      rw [thetaFrobeniusPowHom_apply, tilt_thetaN_xi_eq_p_of_lt T (lt_of_lt_of_le (Finset.mem_range.1 hk) h)]),
      Finset.prod_const, Finset.card_range]
  · exact Finset.prod_eq_zero (i := i) (Finset.mem_range.2 (by omega))
      (by rw [thetaFrobeniusPowHom_apply, tilt_thetaN_xi_eq_zero])

theorem tilt_thetaN_sum_teichmuller_mul_xiProd (T : Tilt p K E) (z : ℕ → ultrametricClosedUnitBallSubring E) (j i : ℕ) (hij : i < j) :
    T.thetaFrobeniusIterate i (∑ l ∈ Finset.range j, WittVector.teichmuller p (z l) * thetaKernelGeneratorProd T l) =
      ∑ l ∈ Finset.range (i + 1), (p : K) ^ l * T.sharp (z l : E) ^ (p ^ i) := by
  rw [← thetaFrobeniusPowHom_apply, map_sum]
  simp_rw [map_mul, thetaFrobeniusPowHom_apply, tilt_thetaN_teichmuller_eq_sharp_pow, tilt_thetaN_xiProd]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
  · intro l hl
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hl
    rw [if_neg (by omega), mul_zero]
  · intro l hl
    rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), mul_comm]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
