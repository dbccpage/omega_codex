import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.Differentiability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem polynomial_family_determinant : DeterminantStatement p := by
  intro _ d e act c up hHT R H0 H1 H0' H1' U T0 T1 n1 n1' c1 c1' hS hS'
  obtain ⟨th, u, hL⟩ := hS.2.2.2.2.1
  have hrad : torsionPointRadius p 0 ∈ admissibleNormRadii ℂ_[p] p := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ 0
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ_[p], ‖cc‖ = torsionPointRadius p 0 := hrad.2.2
  have hP := (hS.2.2.2.2.2 th u hL).2 0
  have hP' := (hS'.2.2.2.2.2 th u hL).2 0
  rw [← hcc] at hP hP' hr0 hr1 hrad
  set r := ‖cc‖ with hr
  set T := tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r with hT
  set E := senDerivation₂ p d e c th with hE
  have hEa : ∀ f f', E (f + f') = E f + E f' := senOperatorE_map_add
  have hEmul : ∀ f f', E (f * f') = E f * f' + f * E f' := senOperatorE_mul
  set c0 := T1 0 0 - T0.trace with hc0
  have hc0T : c0 ∈ T := T.sub_mem (hS'.2.2.1 _ hrad 0 0)
    (by rw [Matrix.trace]; exact T.sum_mem fun i _ => hS.2.2.1 _ hrad i i)
  have hK : ∀ V W : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)),
      (∀ j, hasSenDerivativeAtRadius p act r H1 U (fun i => V i j) (fun i => W i j)) → c0 * V.det = 0 := by
    intro V W hD
    have h1 := congrFun (hP'.1 _ _ (senDifferentiable_det act hr0 hr1 H1 H1' hS'.1 U V W hD)) 0
    have hW : ∀ j, (fun i => W i j) = fun i => E (V i j) + (T0 * V) i j := fun j =>
      hP.1 _ _ (hD j)
    have h2 : ∑ j, (Matrix.updateCol V j (fun i => W i j)).det = E V.det + T0.trace * V.det := by
      rw [derivation_det_eq_sum_updateCol E hEa hEmul V, ← sum_det_updateCol_mul_eq_trace_mul_det V T0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hW j, show (fun i => E (V i j) + (T0 * V) i j) =
        (fun i => E (V i j)) + (fun i => (T0 * V) i j) from rfl, Matrix.det_updateCol_add]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h1
    rw [h2] at h1
    rw [hc0]
    linear_combination -h1
  have hP0 : ∀ k, k ≤ R → ∀ V : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)),
      (∀ i j, V i j ∈ T) →
      (∀ j : Fin R, k ≤ j.val → ∃ w, hasSenDerivativeAtRadius p act r H1 U (fun i => V i j) w) →
      c0 * V.det = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ V _ hV
      choose w hw using fun j : Fin R => hV j (Nat.zero_le _)
      exact hK V (Matrix.of fun i j => w j i) hw
    | succ k ih =>
      intro hk V hVT hV
      set kk : Fin R := ⟨k, hk⟩ with hkk
      have hQ : ∀ u, (∃ w, hasSenDerivativeAtRadius p act r H1 U u w) → (∀ i, u i ∈ T) ∧
          (Matrix.of fun (_ : Fin 1) i => c0 * V.adjugate kk i).mulVec u = 0 := by
        rintro u ⟨w, hw⟩
        refine ⟨hw.1, ?_⟩
        funext z
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_assoc,
          ← Finset.mul_sum]
        rw [← col_adj]
        refine ih (Nat.le_of_succ_le hk) _ (fun i j => ?_) (fun j hj => ?_)
        · rw [Matrix.updateCol_apply]
          split_ifs
          exacts [hw.1 i, hVT i j]
        · by_cases hjk : j = kk
          · subst hjk
            exact ⟨w, by simpa only [Matrix.updateCol_self] using hw⟩
          · have hj' : k + 1 ≤ j.val := by
              have : j.val ≠ k := fun h' => hjk (Fin.ext h')
              omega
            obtain ⟨w', hw'⟩ := hV j hj'
            exact ⟨w', by simpa only [Matrix.updateCol_ne hjk] using hw'⟩
      have hMz := eq_dens hr0 (Matrix.of fun (_ : Fin 1) i => c0 * V.adjugate kk i)
        (fun _ i => T.mul_mem hc0T (adjugate_mem_subring T V hVT kk i))
        (fun v => ∃ w, hasSenDerivativeAtRadius p act r H1 U v w) hQ hP.2
      have h3 := congrFun (congrArg (fun M => Matrix.mulVec M (fun i => V i kk)) hMz) 0
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero] at h3
      have e : V.det = ∑ i, V.adjugate kk i * V i kk := by
        rw [← col_adj V kk (fun i => V i kk), Matrix.updateCol_eq_self]
      rw [e, Finset.mul_sum]
      simpa only [mul_assoc] using h3
  have hfin := hP0 R le_rfl 1 (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [T.one_mem, T.zero_mem])
    (fun j hj => absurd j.isLt (by omega))
  rw [Matrix.det_one, mul_one] at hfin
  exact sub_eq_zero.mp hfin

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
