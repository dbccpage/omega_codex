import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.TorsionPointValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantTermLift.ConstantTermEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.ConstantClassData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.LogarithmsAndCharacters

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi dZ shift)
open AbsoluteGrothendieck.TransportRankOne (iA)
open AbsoluteGrothendieck.ConstantClassPlane.Lft AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_shift_one_iA {h : ℕ} (f : padicIntMvPowerSeries p h) :
    constantCoeff (shift p 1 (iA p f)) = GaussFieldAbelConverse.zc p (constantCoeff f) := by
  rw [TransportRankOne.Res.shift_one_eq_self, iA, ConstantClassPlane.Top.rankOneBaseCp_iota₂, constantCoeff_map]

theorem exists_spanning_eigenvectors_weight_le_one {d e R : ℕ} {act c up U T δ S lam} (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    (hS : ∀ m ∈ S, ∀ r, constantCoeff (m r) = 0) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (v : Fin N → Fin R → ℂ_[p]) (w : Fin N → ℕ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ (∀ l, w l ≤ 1) ∧
      (∀ u, u ∈ Submodule.span ℂ_[p] (Set.range v)) ∧
      (∀ σ ∈ H, ∀ l, constantTermMatrix (U σ) *ᵥ (fun r => σ • v l r) = GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) ^ w l • v l) ∧
      ∀ l, T.map (constantCoeff (σ := Fin (d + 1 + e)) (R := ℂ_[p])) *ᵥ v l = (w l : ℂ_[p]) • v l := by
  obtain ⟨hHT, H0', H1, n1, c', hG, hA⟩ := hB
  obtain ⟨t, u, hL⟩ := hA.2.2.2.2.1
  obtain ⟨y, hy⟩ := hG.2.2.2.2.2 t u hL 0 1 (fun i => by simp)
  obtain ⟨H, h1, h2, -, N, K, L, a, m, w, v, hv, hw, hsp, hT, hN, hσ⟩ := hy 0
  let k : (Fin R → padicComplexPowerSeries p (d + 1 + e)) →+ Fin R → ℂ_[p] :=
    AddMonoidHom.mk' (fun x r => constantCoeff (x r)) fun x x' => funext fun r => map_add _ _ _
  have k1 : ∀ (f : padicComplexPowerSeries p (d + 1 + e)) x, k (f • x) = constantCoeff f • k x := fun f x =>
    funext fun r => map_mul (constantCoeff (R := ℂ_[p])) f (x r)
  have k2 : ∀ x, k (ClosedSurfaceClasses.vectorAtPoint p 1 x) = fun r => GaussFieldAbelConverse.zc p (constantCoeff (x r)) := fun x => funext fun r => constantCoeff_shift_one_iA _
  have k3 : ∀ {x}, ClosedSurfaceClasses.VanishesToOrderModuloSpan p S 1 0 x → k x = 0 := fun {x} ⟨n, f, m, hm, h0⟩ => funext fun r => by
    have := h0 r 0 (by simp [multiIndexTotalDegree])
    rw [coeff_zero_eq_constantCoeff, map_sub, sub_eq_zero, map_sum] at this
    exact this.trans (Finset.sum_eq_zero fun i _ => by rw [map_mul, ClosedSurfaceClasses.vectorAtPoint, constantCoeff_shift_one_iA, hS _ (hm i), map_zero, mul_zero])
  have k4 : ∀ x, constantCoeff (ClosedSurfaceClasses.dz p δ 1 x) = 0 := fun x => by
    simp only [ClosedSurfaceClasses.dz, map_sum, map_mul, map_sub, map_one, constantCoeff_shift_one_iA, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, sub_self, mul_zero,
      Finset.sum_const_zero]
  have k5 : ∀ i x, k ((ClosedSurfaceClasses.Nil p δ 1 (OpenSubgroupModule.lg p lam) y)^[i + 1] x) = 0 := fun i x => by
    rw [Function.iterate_succ_apply', ClosedSurfaceClasses.Nil, map_sub, k1, k1, k4, constantCoeff_lg_eq_zero, zero_smul, zero_smul, sub_zero]
  have k6 : ∀ x, k (ClosedSurfaceClasses.Thc p c t (T.map (shift p 1)) (OpenSubgroupModule.lg p lam) x) =
      T.map (constantCoeff (σ := Fin (d + 1 + e)) (R := ℂ_[p])) *ᵥ k x := fun x => by
    rw [ClosedSurfaceClasses.Thc, map_add, map_add, k1, constantCoeff_lg_eq_zero, zero_smul, add_zero]
    funext r
    show constantCoeff (senDerivation₂ p d e c t (x r)) + constantCoeff (∑ j, shift p 1 (T r j) * x j) = _
    rw [constantCoeff_euler_eq_zero hHT hL, zero_add, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, TransportRankOne.Res.shift_one_eq_self]; rfl
  refine ⟨H, N, fun l => k (v l), w, h1, h2, hw rfl, fun x => ?_, fun σ hs l => ?_, fun l => ?_⟩
  · obtain ⟨b, hb⟩ := hsp fun r => C (x r)
    have := k3 hb
    simp only [map_sub, map_sum, k1, constantCoeff_C, sub_eq_zero] at this
    have e : (k fun r => C (x r)) = x := by
      funext r
      exact constantCoeff_C (σ := Fin (d + 1 + e)) (x r)
    rw [← e, this]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have h3 := k3 (hσ σ hs l)
    simp only [map_sub, map_sum, k1, constantCoeff_C, k2, sub_eq_zero] at h3
    have e1 : ∑ i ∈ Finset.range L, (chi p (σ : padicAbsGaloisGroup p) ^ w l *
        AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) ^ i / (i.factorial : ℂ_[p])) •
        k ((ClosedSurfaceClasses.Nil p δ 1 (OpenSubgroupModule.lg p lam) y)^[i] (v l)) = GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) ^ w l • k (v l) := by
      cases L with
      | zero => rw [show k (v l) = 0 from k3 (hN l), smul_zero, Finset.sum_range_zero]
      | succ L =>
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by rw [k5, smul_zero]]
        simp only [zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero, id]
        rfl
    rw [e1] at h3
    refine Eq.trans ?_ h3
    have e : (fun r => σ • k (v l) r) = ∑ q, (σ • a l q) • fun r => GaussFieldAbelConverse.zc p (constantCoeff (m l q r)) := by
      funext r
      simp only [hv l, map_sum, k1, k2, constantCoeff_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul]
      exact congrArg _ (inertia_smul_zc₂ σ _)
    rw [e, mulVec_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mulVec_smul]
    congr 1
    funext r
    exact (constantCoeff_mulVec_substAction act σ (U σ) (m l q) r).symm
  · have := k3 (hT l)
    rwa [map_sub, map_sub, k6, k1, k1, k4, map_natCast, zero_smul, sub_zero, sub_eq_zero] at this

theorem mul_self_eq_of_spanning_eigenvectors {K : Type} [Field K] {R N : ℕ} (v : Fin N → Fin R → K) (w : Fin N → ℕ) (hw : ∀ l, w l ≤ 1)
    (hsp : ∀ u, u ∈ Submodule.span K (Set.range v)) (T : Matrix (Fin R) (Fin R) K)
    (hT : ∀ l, T *ᵥ v l = (w l : K) • v l) : T * T = T := by
  refine Matrix.ext_iff_mulVec.2 fun u => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp u)
  rw [← mulVec_mulVec]
  simp only [mulVec_sum, mulVec_smul, hT]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hw l) with h | h <;> simp [h]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Og
