import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TaylorCoefficients.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.InversePair
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.Monomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafAssembly.RestrictionInverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.TaylorMaps.RestrictionCompatibility

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {D : FormalLogarithmData S}

theorem iterate_mulByPrime_eq_subst_logInverse (D : FormalLogarithmData S) (m : ℕ) (i : Fin S.g) : S.powerSeriesFamilyIterate D.pp m i =
    subst (fun j : Fin S.g => (C ((p : Cp) ^ m) * D.l j : S.PS)) (D.li i) := by
  induction m generalizing i with
  | zero =>
    simp only [pow_zero, map_one, one_mul]
    exact (D.subst_inverse_right i).symm
  | succ m ih =>
    have e : S.powerSeriesFamilyIterate D.pp m = fun i : Fin S.g => subst (primePowLogFamily D m) (D.li i) := funext ih
    have h0 : ∀ i, constantCoeff (subst (primePowLogFamily D m) (D.li i)) = 0 := fun i =>
      constantCoeff_subst_eq_zero (hasSubst_primePowLogFamily D m) (constantCoeff_primePowLogFamily D m) (D.inverse_constantCoeff i)
    have hs := hasSubst_of_constantCoeff_zero h0
    have h1 : HasSubst (fun j : Fin S.g => (C (p : Cp) * D.l j : S.PS)) :=
      hasSubst_of_constantCoeff_zero fun j => by simp [D.coord.1 j]
    show subst (S.powerSeriesFamilyIterate D.pp m) (D.pp i) = _
    rw [e, FormalLogarithmData.pp, subst_comp_subst_apply h1 hs]
    congr 1
    funext j
    rw [subst_mul hs, subst_C, ← subst_comp_subst_apply (hasSubst_curveLogInv D) (hasSubst_primePowLogFamily D m), D.subst_inverse_left,
      subst_X (hasSubst_primePowLogFamily D m), primePowLogFamily, pow_succ', map_mul, mul_assoc]

theorem constantCoeff_iterate_mulByPrime (D : FormalLogarithmData S) (m : ℕ) (i : Fin S.g) : constantCoeff (S.powerSeriesFamilyIterate D.pp m i) = 0 := by
  rw [iterate_mulByPrime_eq_subst_logInverse]
  exact constantCoeff_subst_eq_zero (hasSubst_primePowLogFamily D m) (constantCoeff_primePowLogFamily D m) (D.inverse_constantCoeff i)

theorem iter_l (D : FormalLogarithmData S) (m : ℕ) (j : Fin S.g) :
    subst (S.powerSeriesFamilyIterate D.pp m) (D.l j) = (C ((p : Cp) ^ m) * D.l j : S.PS) := by
  have e : S.powerSeriesFamilyIterate D.pp m = fun i : Fin S.g => subst (primePowLogFamily D m) (D.li i) := funext (iterate_mulByPrime_eq_subst_logInverse D m)
  rw [e, ← subst_comp_subst_apply (hasSubst_curveLogInv D) (hasSubst_primePowLogFamily D m), D.subst_inverse_left, subst_X (hasSubst_primePowLogFamily D m),
    primePowLogFamily]

theorem k_iter (D : FormalLogarithmData S) {m n : ℕ} (h : m ≤ n) (x : S.Ainf) :
    D.k n x = subst (S.powerSeriesFamilyIterate D.pp (n - m)) (D.k m x) := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_iterate_mulByPrime D (n - m))
  show subst (primePowLogFamily D n) _ = subst _ (subst (primePowLogFamily D m) _)
  rw [subst_comp_subst_apply (hasSubst_primePowLogFamily D m) hs]
  congr 1
  funext j
  rw [primePowLogFamily, primePowLogFamily, subst_mul hs, subst_C, iter_l, ← mul_assoc, ← map_mul, ← pow_add,
    Nat.add_sub_cancel' h]

theorem law_curveLogInv_groupLaw (D : FormalLogarithmData S) : Law D.li D.FormalGroupLawOfLog := by
  intro i
  have hb : HasSubst (both D.li) := hasSubst_of_constantCoeff_zero (constantCoeff_both_eq_zero D.inverse_constantCoeff)
  have hA : HasSubst (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) :=
    hasSubst_of_constantCoeff_zero fun j => by
      rw [map_add, constantCoeff_inL_eq_zero (D.coord.1 j), constantCoeff_inR_eq_zero (D.coord.1 j), add_zero]
  rw [FormalLogarithmData.FormalGroupLawOfLog, subst_comp_subst_apply hA hb, addV]
  congr 1
  funext j
  rw [subst_add hb, inL, inR, subst_comp_subst_apply hasSubst_X_inl hb, subst_comp_subst_apply hasSubst_X_inr hb]
  simp only [subst_X hb]
  show _ = subst (fun s => subst _ (D.li s)) (D.l j) + subst (fun s => subst _ (D.li s)) (D.l j)
  rw [← subst_comp_subst_apply (hasSubst_curveLogInv D) hasSubst_X_inl, ← subst_comp_subst_apply (hasSubst_curveLogInv D) hasSubst_X_inr, D.subst_inverse_left,
    subst_X hasSubst_X_inl, subst_X hasSubst_X_inr]

theorem currySeries_subst_powerSeriesFamilyIterate (hC : CurveStatement) (hDe : D.PDe) (m : ℕ) (f : S.PS) :
    cur (subst D.FormalGroupLawOfLog (subst (S.powerSeriesFamilyIterate D.pp m) f)) =
      subst (fun i : Fin S.g => MvPowerSeries.map (C : Cp →+* S.PS) (S.powerSeriesFamilyIterate D.pp m i))
        ((fun I : Fin S.g →₀ ℕ => subst (S.powerSeriesFamilyIterate D.pp m) (D.TranslateCoefficient I f)) :
          MvPowerSeries (Fin S.g) S.PS) := by
  have hFl : HasSubst D.FormalGroupLawOfLog := hasSubst_of_constantCoeff_zero fun i => (hDe.1 i).2
  refine Eq.trans ?_ ((hC Cp (Fin S.g) (Fin S.g)).2.2.2.1 _ _ (constantCoeff_iterate_mulByPrime D m) (constantCoeff_iterate_mulByPrime D m)
    (subst D.FormalGroupLawOfLog f))
  congr 1
  show _ = subst (both (S.powerSeriesFamilyIterate D.pp m)) (subst D.FormalGroupLawOfLog f)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_iterate_mulByPrime D m)) hFl,
    subst_comp_subst_apply hFl (hasSubst_of_constantCoeff_zero (constantCoeff_both_eq_zero (constantCoeff_iterate_mulByPrime D m)))]
  congr 1
  funext i
  have := subst_scaledLog_groupLaw_compat hDe D.inverse_constantCoeff (law_curveLogInv_groupLaw D) ((p : Cp) ^ m) i
  simp only [← iterate_mulByPrime_eq_subst_logInverse] at this
  exact this.symm

end

end AbsoluteGrothendieck.TiltCurvesLeaf
