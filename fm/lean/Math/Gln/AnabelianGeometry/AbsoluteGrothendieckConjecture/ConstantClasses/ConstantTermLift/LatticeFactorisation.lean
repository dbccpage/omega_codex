import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.ConstantClassPlane.Lft

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  MvPowerSeries Matrix Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem latticeFactorisation_continuous_zc : Continuous (GaussFieldAbelConverse.zc p) :=
  (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) fun a => AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe a).continuous

theorem constantCoeff_substAction (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    constantCoeff (openActionSubst p act σ f) = constantCoeff f := by
  have h0 : ∀ i : Fin h, constantCoeff ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1) = 0 := fun i => by
    rw [map_sub, map_one, map_prod,
      Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _, sub_self]
  have ha := hasSubst_of_constantCoeff_zero h0
  have h1 := constantCoeff_subst_eq_zero ha h0 (f := f - C (constantCoeff f)) (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h1
  exact h1

def constantTermMatrix (U : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) : Matrix (Fin R) (Fin R) ℂ_[p] :=
  U.map fun f => GaussFieldAbelConverse.zc p (constantCoeff f)

theorem constantCoeff_mulVec_substAction (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (U : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (m : Fin R → padicIntMvPowerSeries p h) (r : Fin R) :
    GaussFieldAbelConverse.zc p (constantCoeff ((U *ᵥ fun r' => openActionSubst p act σ (m r')) r)) =
      (constantTermMatrix U *ᵥ fun r' => GaussFieldAbelConverse.zc p (constantCoeff (m r'))) r := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, constantCoeff_substAction, constantTermMatrix, Matrix.map_apply]

theorem taylorCoeff_zero_eq_zc_constantCoeff (f : padicIntMvPowerSeries p h) : padicSeriesTaylorCoeff p (0 : Fin h → ℂ_[p]) f 0 = GaussFieldAbelConverse.zc p (constantCoeff f) := by
  unfold padicSeriesTaylorCoeff
  rw [tsum_eq_single 0]
  · simp only [Finsupp.zero_apply, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      Finset.prod_const_one, coeff_zero_eq_constantCoeff_apply]
    rfl
  · intro J hJ
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hJ
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    have : J i - (0 : Fin h →₀ ℕ) i ≠ 0 := by simpa using hi
    rw [Pi.zero_apply, zero_pow this, mul_zero]

theorem eq_zero_of_multiIndexTotalDegree_le_zero {I : Fin h →₀ ℕ} (hI : multiIndexTotalDegree I ≤ 0) : I = 0 := by
  ext i
  by_contra hi
  have h1 : I i ≤ multiIndexTotalDegree I :=
    Finset.single_le_sum (f := fun j => I j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  exact hi (by simp only [Finsupp.zero_apply]; omega)

theorem norm_constantCoeff_le_of_mem_maximalIdeal_pow {k : ℕ} {f : padicIntMvPowerSeries p h} (hf : f ∈ padicSeriesMaximalIdeal p h ^ k) :
    ‖constantCoeff f‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have hle : Ideal.map (constantCoeff (σ := Fin h) (R := ℤ_[p])) (padicSeriesMaximalIdeal p h) ≤
      Ideal.span {(p : ℤ_[p])} := by
    rw [padicSeriesMaximalIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | ⟨i, rfl⟩
    · rw [constantCoeff_C]; exact Ideal.subset_span rfl
    · simp
  have h1 := Ideal.mem_map_of_mem (constantCoeff (σ := Fin h) (R := ℤ_[p])) hf
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hle k h1
  rw [Ideal.span_singleton_pow] at h2
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr h2

theorem continuous_constantCoeff_of_isLocallyConstant {Z : Type} [TopologicalSpace Z] (D : Z → padicIntMvPowerSeries p h)
    (hD : ∀ k : ℕ, IsLocallyConstant fun y => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D y)) :
    Continuous fun y => constantCoeff (D y) := by
  refine continuous_iff_continuousAt.mpr fun y0 => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(hD k).eventually_eq y0] with y hy
  rw [dist_eq_norm, ← map_sub]
  exact (norm_constantCoeff_le_of_mem_maximalIdeal_pow (Ideal.Quotient.eq.mp hy)).trans_lt hk

theorem exists_linearForm_of_continuous_additive {V : Type} [Group V] [TopologicalSpace V] [CompactSpace V] (ab : V → Fin h → ℤ_[p])
    (hc : Continuous ab) (hadd : ∀ u v, ab (u * v) = ab u + ab v) (hs : Function.Surjective ab)
    (φ : V → ℂ_[p]) (hφc : Continuous φ) (hφ : ∀ u v, φ (u * v) = φ u + φ v)
    (hk : ∀ v, ab v = 0 → φ v = 0) :
    ∃ lam : Fin h → ℂ_[p], ∀ v, φ v = ∑ i, lam i * GaussFieldAbelConverse.zc p (ab v i) := by
  classical
  have hw : ∀ u v, ab u = ab v → φ u = φ v := fun u v huv => by
    have e : u * (u⁻¹ * v) = v := by group
    have h1 := hadd u (u⁻¹ * v)
    have h2 := hφ u (u⁻¹ * v)
    rw [e] at h1 h2
    rw [huv, left_eq_add] at h1
    rw [h2, hk _ h1, add_zero]
  let g : (Fin h → ℤ_[p]) → ℂ_[p] := fun a => φ (Function.surjInv hs a)
  have hg : ∀ v, g (ab v) = φ v := fun v => hw _ _ (Function.surjInv_eq hs _)
  have hgc : Continuous g :=
    (IsQuotientMap.of_surjective_continuous hs hc).continuous_iff.mpr
      (by rw [show g ∘ ab = φ from funext hg]; exact hφc)
  let ψ : (Fin h → ℤ_[p]) →+ ℂ_[p] := AddMonoidHom.mk' g fun a b => by
    obtain ⟨u, rfl⟩ := hs a
    obtain ⟨v, rfl⟩ := hs b
    rw [← hadd, hg, hg, hg, hφ]
  have hψc : Continuous ψ := hgc
  have h1 : ∀ (i : Fin h) (c : ℤ_[p]), ψ (Pi.single i c) = ψ (Pi.single i 1) * GaussFieldAbelConverse.zc p c := by
    intro i c
    refine PadicInt.denseRange_natCast.induction_on c (isClosed_eq ?_ ?_) fun n => ?_
    · exact hψc.comp (continuous_single (A := fun _ : Fin h => ℤ_[p]) i)
    · exact continuous_const.mul latticeFactorisation_continuous_zc
    · have : (Pi.single i (n : ℤ_[p]) : Fin h → ℤ_[p]) = n • Pi.single i 1 := by
        rw [← Pi.single_nsmul, nsmul_one]
      rw [this, map_nsmul, map_natCast, nsmul_eq_mul, mul_comm]
  refine ⟨fun i => ψ (Pi.single i 1), fun v => ?_⟩
  rw [← hg]
  show ψ (ab v) = _
  conv_lhs => rw [← Finset.univ_sum_single (ab v), map_sum]
  exact Finset.sum_congr rfl fun i _ => h1 i _

end

end AbsoluteGrothendieck.ConstantClassPlane.Lft
