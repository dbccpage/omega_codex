import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.InversePair
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule AbsoluteGrothendieck.MultivariableSenOperator.Leaf MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem coeff_single_eq_constantCoeff_pderiv {g : ℕ} (f : MvPowerSeries (Fin g) Cp) (j : Fin g) :
    coeff (Finsupp.single j 1) f = constantCoeff (pderiv (R := Cp) j f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp

theorem cc_pderiv_subst {g g' : ℕ} {a : Fin g → MvPowerSeries (Fin g') Cp}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries (Fin g) Cp) (j : Fin g') :
    constantCoeff (pderiv (R := Cp) j (subst a f)) =
      ∑ i, constantCoeff (pderiv (R := Cp) i f) * constantCoeff (pderiv (R := Cp) j (a i)) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [pderiv_subst_eq_sum ha, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, constantCoeff_subst_of_constantCoeff_eq_zero ha ha0]

theorem pderiv_rescale {g : ℕ} (c : Cp) (f : MvPowerSeries (Fin g) Cp) (i : Fin g) :
    pderiv (R := Cp) i (rescale (fun _ : Fin g => c) f) =
      C c * rescale (fun _ : Fin g => c) (pderiv (R := Cp) i f) := by
  classical
  ext n
  rw [coeff_pderiv, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_pderiv,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero c), Finsupp.prod_fintype _ _ (fun _ => pow_zero c)]
  have h : ∏ k : Fin g, c ^ ((n + Finsupp.single i 1 : Fin g →₀ ℕ) k) = c * ∏ k : Fin g, c ^ n k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun k => c ^ n k) (Finset.mem_univ i)]
    rw [Finsupp.add_apply, Finsupp.single_eq_same, pow_succ]
    have : ∏ x ∈ Finset.univ.erase i, c ^ ((n + Finsupp.single i 1 : Fin g →₀ ℕ) x) =
        ∏ x ∈ Finset.univ.erase i, c ^ n x := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
    rw [this]; ring
  rw [h]; ring

variable (S : W4Base p Cp G)

theorem logCoordinates_lin_nsmul (n : ℕ) (a : padicRationalSpace p S.h) : S.lin (n • a) = n • S.lin a := by
  induction n with
  | zero => simp [aedeca_lin_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, aedeca_lin_add, ih]

theorem lin_psmul (a : padicRationalSpace p S.h) :
    S.lin ((p : ℚ_[p]) • a) = fun i => (p : Cp) * S.lin a i := by
  rw [Nat.cast_smul_eq_nsmul, logCoordinates_lin_nsmul]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]

theorem psmul_lat (a : padicRationalSpace p S.h) (n : ℕ) (ha : a ∈ S.lat n) :
    (p : ℚ_[p]) • a ∈ S.lat n := by
  rw [Nat.cast_smul_eq_nsmul]
  exact nsmul_mem ha p

end

end AbsoluteGrothendieck.TiltCurvesLeaf
