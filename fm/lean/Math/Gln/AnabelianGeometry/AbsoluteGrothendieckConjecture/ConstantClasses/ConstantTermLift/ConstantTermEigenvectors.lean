import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantTermLift.LatticeFactorisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantTermLift.IdempotentFactorisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main

namespace AbsoluteGrothendieck.ConstantClassPlane.Lft

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  MvPowerSeries Matrix Topology Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem inertia_smul_zc₂ (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • GaussFieldAbelConverse.zc p a = GaussFieldAbelConverse.zc p a :=
  AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe σ a

theorem powerSeriesAction_C (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (a : ℂ_[p]) :
    semilinearSeriesAction₂ p act σ (C a) = C (σ • a) := by
  have : (fun I => σ • coeff I (C a : padicComplexPowerSeries p h) : padicComplexPowerSeries p h) = C (σ • a) := by
    classical
    funext I
    show σ • coeff I (C a : padicComplexPowerSeries p h) = coeff I (C (σ • a) : padicComplexPowerSeries p h)
    rw [coeff_C, coeff_C]
    split_ifs
    · rfl
    · exact smul_zero σ
  unfold semilinearSeriesAction₂
  rw [this, subst_C]

theorem exists_spanning_eigenvectors_weight_zero_one {act : OpenInertiaAction p h} {H0 : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} (hG : galoisOpenActionCocycleData p h R act H0 U) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (v : Fin N → Fin R → ℂ_[p]) (w : Fin N → ℕ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ (∀ l, w l ≤ 1) ∧
      (∀ u, u ∈ Submodule.span ℂ_[p] (Set.range v)) ∧
      ∀ σ ∈ H, ∀ l, constantTermMatrix (U σ) *ᵥ (fun r => σ • v l r) = GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) ^ w l • v l := by
  classical
  obtain ⟨⟨-, h0⟩, -, -, -, hj⟩ := hG
  obtain ⟨Hz, hzo, hzle, -, N, K, c, m, w, hw, heq, hsp⟩ := hj 0 0 (fun i => by simp) 0
  have hd0 : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by simp [multiIndexTotalDegree]
  have hjet : ∀ (m : Fin R → padicIntMvPowerSeries p h) r,
      padicSeriesVecJet p 0 (0 : Fin h → ℂ_[p]) m r 0 = GaussFieldAbelConverse.zc p (constantCoeff (m r)) := fun m r => by
    unfold padicSeriesVecJet
    rw [if_pos hd0.le, taylorCoeff_zero_eq_zc_constantCoeff]
  let ev : (Fin R → (Fin h →₀ ℕ) → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) :=
    { toFun := fun f r => f r 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev : ∀ m : Fin R → padicIntMvPowerSeries p h, ev (padicSeriesVecJet p 0 (0 : Fin h → ℂ_[p]) m) =
      fun r => GaussFieldAbelConverse.zc p (constantCoeff (m r)) := fun m => funext fun r => hjet m r
  refine ⟨Hz, N, fun l => ev (∑ q, c l q • padicSeriesVecJet p 0 0 (m l q)), w, hzo, hzle.trans h0, hw rfl,
    fun u => ?_, fun σ hσ l => ?_⟩
  · have h1 := hsp (fun r I => if I = 0 then u r else 0) fun r I hI => by
      rw [if_neg]
      rintro rfl
      omega
    have h2 := Submodule.mem_map_of_mem (f := ev) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    have e : ev (fun r I => if I = 0 then u r else 0) = u := funext fun r => by simp [ev]
    rw [e] at h2
    exact h2
  · have h1 := congrArg ev (heq σ hσ l)
    rw [map_smul] at h1
    refine Eq.trans ?_ h1
    have e : (fun r => σ • ev (∑ q, c l q • padicSeriesVecJet p 0 0 (m l q)) r) =
        ∑ q, (σ • c l q) • fun r => GaussFieldAbelConverse.zc p (constantCoeff (m l q r)) := by
      funext r
      simp only [map_sum, map_smul, hev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul]
      exact congrArg _ (inertia_smul_zc₂ σ _)
    rw [e, mulVec_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mulVec_smul, map_smul, hev]
    congr 1
    funext r
    exact (constantCoeff_mulVec_substAction act σ (U σ) (m l q) r).symm

theorem senOperator_origin_on_eigenvector (hp3 : 3 ≤ p) (hJ : ThetaEigenvalueOnJets p) {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c up U T}
    (hB : Bare p d e R act c up U T) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (v : Fin R → ℂ_[p]) (w : ℕ)
    (hv : ∀ σ ∈ H, constantTermMatrix (U σ) *ᵥ (fun r => σ • v r) = GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) ^ w • v) :
    T.map (constantCoeff (σ := Fin (d + 1 + e)) (R := ℂ_[p])) *ᵥ v = (w : ℂ_[p]) • v := by
  obtain ⟨-, H0, H1, n1, c', -, -, -, -, -, ⟨t, u, htu⟩, -⟩ := id hB
  have hd0 : multiIndexTotalDegree (0 : Fin (d + 1 + e) →₀ ℕ) ≤ 0 := by simp [multiIndexTotalDegree]
  funext r
  have h1 := hJ hp3 d e R act c up U T hB H (fun r => C (v r)) (w : ℤ) 0 hH
    (fun σ hσ r I hI => by
      rw [eq_zero_of_multiIndexTotalDegree_le_zero hI, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_C, zpow_natCast]
      refine Eq.trans ?_ (congrFun (hv σ hσ) r)
      simp only [semilinearVectorAction₂, cocycleOverPadicComplex, powerSeriesAction_C, Matrix.mulVec, dotProduct, map_sum, map_mul,
        constantCoeff_C, Matrix.map_apply, constantCoeff_map, constantTermMatrix]
      rfl) t u htu r 0 hd0
  have hE : senDerivation₂ p d e c t (C (v r)) = 0 := by
    unfold senDerivation₂
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (pderiv (R := ℂ_[p]) i) (C (v r) : padicComplexPowerSeries p (d + 1 + e)) = 0 :=
      Derivation.map_algebraMap _ (v r)
    rw [this, mul_zero]
  rw [hE, zero_add, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_C, Int.cast_natCast] at h1
  refine Eq.trans ?_ h1
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, constantCoeff_C, Matrix.map_apply]

end

end AbsoluteGrothendieck.ConstantClassPlane.Lft
