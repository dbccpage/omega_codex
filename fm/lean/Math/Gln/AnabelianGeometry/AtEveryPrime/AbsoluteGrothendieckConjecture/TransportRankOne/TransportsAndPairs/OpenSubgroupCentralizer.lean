import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.OpenSubgroupCentralizer
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationQuotientMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.CentralElements

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem markedPair_ab_pow_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {b : X.F} (hb : b ∈ M.V) (n : ℕ) : M.ab (b ^ n) = n • M.ab b := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact abelianCoords_one hP.2.2.1
  | succ n ih => rw [pow_succ, markedPair_ab_mul_atEveryPrime p M act hP (M.V.pow_mem hb n) hb, ih, succ_nsmul]

theorem foxDerivation_pow_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hF : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U)
    {b : X.F} (hb : b ∈ M.V) (n : ℕ) :
    M.D (b ^ n) = (∑ k ∈ Finset.range n, th p (M.ab b) ^ k) • M.D b := by
  induction n with
  | zero =>
    have h1 := hF.1 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one, abelianCoords_one hP.2.2.1, th_zero_eq_one, one_smul] at h1
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, zero_smul]
    funext r
    have := congrFun h1 r
    simp only [Pi.add_apply] at this
    simpa using this
  | succ n ih =>
    have hS : th p (M.ab b) * ∑ k ∈ Finset.range n, th p (M.ab b) ^ k + 1 =
        ∑ k ∈ Finset.range (n + 1), th p (M.ab b) ^ k := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => (pow_succ' _ _).symm
    rw [pow_succ', hF.1 b hb _ (M.V.pow_mem hb n), ih, ← hS, smul_smul, add_smul, one_smul]
    exact add_comm _ _

theorem ab_eq_zero_of_commute_open_subgroup_atEveryPrime {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (k : ℕ) (hV : M.IsModPowerKernel k M'.V) (act : OpenInertiaAction p M.h)
    (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hF : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U) (hR : 2 ≤ M.R)
    {κ : X.F} (hκ : κ ∈ M.V) (hc : ∀ w ∈ M'.V, κ * w = w * κ) : M.ab κ = 0 := by
  have hN0 : (p ^ k : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hpow : ∀ r, (M.b r : X.F) ^ (p ^ k) ∈ M'.V := fun r =>
    (hV _).2 ⟨M.V.pow_mem (M.b r).2 _, fun i => Dvd.intro (M.ab (M.b r : X.F) i) (by
      rw [markedPair_ab_pow_atEveryPrime M act hP (M.b r).2, Pi.smul_apply, nsmul_eq_mul]; push_cast; ring)⟩
  obtain ⟨i, hi⟩ := exists_ab_basis_ne_zero_atEveryPrime M act hP
  obtain ⟨j, hj⟩ : ∃ j : Fin M.R, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  have hDb : ∀ r, M.D (M.b r : X.F) = Pi.single r 1 := fun r => hF.2.1 r
  set S : Fin M.R → padicIntMvPowerSeries p M.h := fun r => ∑ k' ∈ Finset.range (p ^ k), th p (M.ab (M.b r : X.F)) ^ k'
  have he : ∀ r s, M.D κ s + th p (M.ab κ) * (S r * (Pi.single r 1 : Fin M.R → padicIntMvPowerSeries p M.h) s) =
      S r * (Pi.single r 1 : Fin M.R → padicIntMvPowerSeries p M.h) s + th p (M.ab (M.b r : X.F)) ^ (p ^ k) * M.D κ s := by
    intro r s
    have hw : (M.b r : X.F) ^ (p ^ k) ∈ M.V := M.V.pow_mem (M.b r).2 _
    have h1 := hF.1 κ hκ _ hw
    have h2 := hF.1 _ hw κ hκ
    rw [hc _ (hpow r), h2, foxDerivation_pow_atEveryPrime M act hP U hF (M.b r).2, hDb, markedPair_ab_pow_atEveryPrime M act hP (M.b r).2,
      th_nsmul_eq_pow] at h1
    have := congrFun h1 s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination -this
  have hti : th p (M.ab (M.b i : X.F)) ^ (p ^ k) - 1 ≠ 0 := by
    intro h
    rw [← th_nsmul_eq_pow] at h
    have h2 := eq_zero_of_th_eq_one (sub_eq_zero.1 h)
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hN0 h3
    · exact hi h3
  have hd : M.D κ j = 0 := by
    have e1 := he i j
    rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero] at e1
    have e2 : (th p (M.ab (M.b i : X.F)) ^ (p ^ k) - 1) * M.D κ j = 0 := by linear_combination -e1
    exact (mul_eq_zero.1 e2).resolve_left hti
  have hSj : S j ≠ 0 := by
    intro h
    have hc1 : ∀ a : Fin M.h → ℤ_[p], MvPowerSeries.constantCoeff (th p a) = 1 :=
      fun a => AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_cc a
    have hcc : MvPowerSeries.constantCoeff (S j) = ((p ^ k : ℕ) : ℤ_[p]) := by
      simp only [S, map_sum, map_pow, hc1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
    rw [h, map_zero] at hcc
    exact hN0 (by exact_mod_cast hcc.symm)
  have e3 := he j j
  rw [Pi.single_eq_same, hd] at e3
  have e4 : (th p (M.ab κ) - 1) * S j = 0 := by linear_combination e3
  exact eq_zero_of_th_eq_one (sub_eq_zero.1 ((mul_eq_zero.1 e4).resolve_right hSj))

end

end AbsoluteGrothendieck.TransportRankOne.Pair
