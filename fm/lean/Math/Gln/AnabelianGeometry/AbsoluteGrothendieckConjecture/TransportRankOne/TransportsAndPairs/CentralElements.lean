import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem th_zero_eq_one {h : ℕ} : th p (0 : Fin h → ℤ_[p]) = 1 := AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one (p := p)

theorem eq_zero_of_th_eq_one {h : ℕ} {a : Fin h → ℤ_[p]} (ha : th p a = 1) : a = 0 := by
  have e : AbsoluteGrothendieck.DeterminantFactorization.grp p a = AbsoluteGrothendieck.DeterminantFactorization.grp p 0 := ha.trans th_zero_eq_one.symm
  calc a = AbsoluteGrothendieck.DeterminantFactorization.lin p (AbsoluteGrothendieck.DeterminantFactorization.grp p a) := (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.lin_grp (p := p) a).symm
    _ = AbsoluteGrothendieck.DeterminantFactorization.lin p (AbsoluteGrothendieck.DeterminantFactorization.grp p 0) := by rw [e]
    _ = 0 := AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.lin_grp (p := p) 0

theorem exists_ab_basis_ne_zero {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab) :
    ∃ r, M.ab (M.b r : X.F) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hb : IsFreeProPBasis p M.V M.R M.b := M.ex.2.1
  have hab := hP.2.2.1
  have hal : ∀ k, IsLocallyConstant fun v : M.V => fun j => PadicInt.toZModPow k (M.ab (v : X.F) j) :=
    fun k => isLocallyConstant_pi_fin fun j => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict
  have key := crossedMap_ext_of_basis (p := p) (h := M.h) hb (a := fun v : M.V => M.ab (v : X.F))
    (fun v w => abelianCoords_mul hab v.2 w.2) hal (E1 := fun v : M.V => th p (M.ab (v : X.F)) - 1)
    (E2 := fun _ => 0)
    (fun v w => by
      show th p (M.ab ((v : X.F) * w)) - 1 = _
      rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add]; ring)
    (fun v w => by simp)
    (fun k => by
      simp only [map_sub, map_one]
      exact (isLocallyConstant_mk_binomialMonomial hab k).sub (IsLocallyConstant.const _))
    (fun k => IsLocallyConstant.const _)
    (fun r => by
      show th p (M.ab (M.b r : X.F)) - 1 = 0
      rw [hcon r, th_zero_eq_one, sub_self])
  obtain ⟨v, hv, hv1⟩ := hP.2.2.2.1 (Pi.single (⟨0, by show 0 < M.d + 1 + M.e; omega⟩ : Fin M.h) 1)
  have h1 : th p (M.ab v) - 1 = 0 := key ⟨v, hv⟩
  have h2 := eq_zero_of_th_eq_one (sub_eq_zero.1 h1)
  rw [hv1] at h2
  have h3 := congrFun h2 ⟨0, by show 0 < M.d + 1 + M.e; omega⟩
  simp at h3

theorem ab_eq_zero_of_central₃ {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hF : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U) (hR : 2 ≤ M.R)
    {κ : X.F} (hκ : κ ∈ M.V) (hc : ∀ w ∈ M.V, κ * w = w * κ) : M.ab κ = 0 := by
  obtain ⟨i, hi⟩ := exists_ab_basis_ne_zero M act hP
  obtain ⟨j, hj⟩ : ∃ j : Fin M.R, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  have hDb : ∀ r, M.D (M.b r : X.F) = Pi.single r 1 := fun r => hF.2.1 r
  have he : ∀ r s, M.D κ s + th p (M.ab κ) * (Pi.single r 1 : Fin M.R → padicIntMvPowerSeries p M.h) s =
      (Pi.single r 1 : Fin M.R → padicIntMvPowerSeries p M.h) s + th p (M.ab (M.b r : X.F)) * M.D κ s := by
    intro r s
    have h1 := hF.1 κ hκ _ (M.b r).2
    have h2 := hF.1 _ (M.b r).2 κ hκ
    rw [hc _ (M.b r).2, h2, hDb] at h1
    have := congrFun h1 s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination -this
  have hthi : th p (M.ab (M.b i : X.F)) - 1 ≠ 0 := fun h => hi (eq_zero_of_th_eq_one (sub_eq_zero.1 h))
  have hd : M.D κ j = 0 := by
    have e1 := he i j
    rw [Pi.single_eq_of_ne hj] at e1
    have e2 : (th p (M.ab (M.b i : X.F)) - 1) * M.D κ j = 0 := by linear_combination -e1
    exact (mul_eq_zero.1 e2).resolve_left hthi
  have e3 := he j j
  rw [Pi.single_eq_same, hd] at e3
  have e4 : th p (M.ab κ) = 1 := by linear_combination e3
  exact eq_zero_of_th_eq_one e4

end
end AbsoluteGrothendieck.TransportRankOne.Pair
