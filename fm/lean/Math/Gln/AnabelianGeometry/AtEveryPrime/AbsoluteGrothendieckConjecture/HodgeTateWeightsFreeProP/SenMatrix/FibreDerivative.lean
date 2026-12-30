import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.FibreDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.DifferentiableEvaluation

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senMatrix_at_torsion_of_finite_rank_atEveryPrime (hB1 : finiteRankSenDerivativeAtEveryPrime p) (hev : evalEquivariantAtTorsionAtEveryPrime p) : senMatrixAtTorsionPointAtEveryPrime p := by
  intro hp3 h R H Hz a U n z Th hM hz hHzo hHzH hfix hTh hD
  rcases Nat.eq_zero_or_pos R with hR0 | hR
  · subst hR0
    refine ⟨⟨fun v w _ _ => funext fun i => i.elim0, fun v _ ε hε =>
      ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩⟩, fun v _ => funext fun i => i.elim0⟩
    unfold vectorSupNorm
    rw [Real.iSup_of_isEmpty]
    exact hε
  have hne : Nonempty (Fin R × (Fin h →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  have hneR : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hzc := norm_div_sharpRootEpsilonSubOne_le_one_atEveryPrime p hp3 n z hz
  obtain ⟨hbd, -⟩ := hev hp3 H a U n z hM hz
  set c := sharpRootEpsilonSubOneAtEveryPrime p (by omega) n with hc
  set Un := rescaledActionMatrixAtEveryPrime p (by omega) a U n with hUn
  let S : Set (Fin R → ℂ_[p]) := {y | ∃ u, tendstoZeroCofinite p u ∧ (∃ w, hasSenDerivAt p H Un u w) ∧
    y = evalRescaledVector p c z u}
  have hspan : Submodule.span ℂ_[p] S = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hcl : IsClosed (Submodule.span ℂ_[p] S : Set (Fin R → ℂ_[p])) :=
      Submodule.closed_of_finiteDimensional _
    rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, b, u, hu, hlt⟩ := hD.2 (constantCoeffVector y) (constantCoeffVector_c0 y) ε hε
    have hC0s : ∀ l ∈ (Finset.univ : Finset (Fin k)), tendstoZeroCofinite p (b l • u l) :=
      fun l _ => op_c0_smul _ (hu l).1
    refine ⟨∑ l, b l • evalRescaledVector p c z (u l), Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u l, (hu l).1, (hu l).2, rfl⟩), ?_⟩
    rw [dist_eq_norm]
    have hd0 := op_c0_sub (constantCoeffVector_c0 (h := h) y) (op_c0_sum _ hC0s)
    have e : y - ∑ l, b l • evalRescaledVector p c z (u l) =
        evalRescaledVector p c z (constantCoeffVector y - ∑ l, b l • u l) := by
      rw [evalRescaledVector_sub c z hzc (constantCoeffVector_c0 y) (op_c0_sum _ hC0s), evalRescaledVector_lift,
        evalRescaledVector_sum c z hzc _ hC0s]
      simp only [evalRescaledVector_smul]
    rw [e]
    refine lt_of_le_of_lt ?_ hlt
    exact (pi_norm_le_iff_of_nonneg (op_vnorm_nonneg _)).2 fun i => hbd _ hd0 i
  obtain ⟨bS, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] S
  have hbtop : ⊤ ≤ Submodule.span ℂ_[p] (Set.range ((↑) : bS → Fin R → ℂ_[p])) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let B := Module.Basis.mk hbli hbtop
  let eqv : bS ≃ Fin R := B.indexEquiv (Pi.basisFun ℂ_[p] (Fin R))
  let B' := B.reindex eqv
  have hB' : ∀ l, B' l = ((eqv.symm l : bS) : Fin R → ℂ_[p]) := fun l => by
    simp only [B', B, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  have hmem : ∀ l, ∃ uu, tendstoZeroCofinite p uu ∧ (∃ w, hasSenDerivAt p H Un uu w) ∧
      B' l = evalRescaledVector p c z uu := fun l => by
    rw [hB']
    exact hbS (eqv.symm l).2
  choose u hu0 hud huE using hmem
  let L : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) :=
    B'.constr ℂ_[p] fun l => evalRescaledVector p c z (infiniteMatrixMulVec p Th (u l))
  let Θ : Fin R → Fin R → ℂ_[p] := fun i j => LinearMap.toMatrix' L i j
  have hL : ∀ y, infiniteMatrixMulVec p Θ y = L y := by
    intro y
    rw [app_fin, ← LinearMap.toMatrix'_mulVec L y]
    funext i
    simp [Θ, Matrix.mulVec, dotProduct]
  have hLB : ∀ l, L (B' l) = evalRescaledVector p c z (infiniteMatrixMulVec p Th (u l)) := fun l =>
    B'.constr_basis ℂ_[p] _ l
  have hu'd : ∀ l, hasSenDerivAt p Hz (fibreMatrix p U z) (B' l) (infiniteMatrixMulVec p Θ (B' l)) := by
    intro l
    obtain ⟨w, hw⟩ := hud l
    have hw' := hD.1 _ _ (hu0 l) hw
    rw [hL, hLB, huE l, ← hw']
    exact hasSenDerivAt_evalRescaledVector_atEveryPrime p hp3 hev hR hM hz hHzo hfix (hu0 l) hw
  have hΘ := hB1 hp3 R Hz (fibreMatrix p U z) Θ (⇑B') hHzo B'.linearIndependent hu'd
  have hC : ∀ uu, tendstoZeroCofinite p uu → (∃ w, hasSenDerivAt p H Un uu w) →
      evalRescaledVector p c z (infiniteMatrixMulVec p Th uu) = L (evalRescaledVector p c z uu) := by
    rintro uu huu ⟨w, hw⟩
    have hw' := hD.1 _ _ huu hw
    have := hΘ _ _ (hasSenDerivAt_evalRescaledVector_atEveryPrime p hp3 hev hR hM hz hHzo hfix huu hw)
    rw [hw', hL] at this
    exact this
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hD' : ∀ v, tendstoZeroCofinite p v → evalRescaledVector p c z (infiniteMatrixMulVec p Th v) = L (evalRescaledVector p c z v) := by
    intro v hv
    have hThv := op_app_c0 hTh hv
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuous_iff.1 hLc 0 (ε / 2) hε2
    have hK0 : 0 ≤ matrixSupNorm Th := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
    have hK : 0 < matrixSupNorm Th + 1 := by linarith
    obtain ⟨k, b, uu, huu, hlt⟩ :=
      hD.2 v hv (min δ0 (ε / 2 / (matrixSupNorm Th + 1))) (lt_min hδ0 (div_pos hε2 hK))
    have hC0s : ∀ l ∈ (Finset.univ : Finset (Fin k)), tendstoZeroCofinite p (b l • uu l) :=
      fun l _ => op_c0_smul _ (huu l).1
    have hs := op_c0_sum _ hC0s
    have hr := op_c0_sub hv hs
    have hThs := op_app_c0 hTh hs
    have hThr := op_app_c0 hTh hr
    have hsE : evalRescaledVector p c z (infiniteMatrixMulVec p Th (∑ l, b l • uu l)) =
        L (evalRescaledVector p c z (∑ l, b l • uu l)) := by
      rw [op_app_sum hTh _ hC0s,
        evalRescaledVector_sum c z hzc _ fun l _ => (op_app_c0 hTh (hC0s l (Finset.mem_univ l))).1,
        evalRescaledVector_sum c z hzc _ hC0s, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [op_app_smul, evalRescaledVector_smul, evalRescaledVector_smul, map_smul, hC _ (huu l).1 (huu l).2]
    have e : evalRescaledVector p c z (infiniteMatrixMulVec p Th v) - L (evalRescaledVector p c z v) =
        evalRescaledVector p c z (infiniteMatrixMulVec p Th (v - ∑ l, b l • uu l)) -
          L (evalRescaledVector p c z (v - ∑ l, b l • uu l)) := by
      rw [op_app_sub hTh hv hs, evalRescaledVector_sub c z hzc hThv.1 hThs.1,
        evalRescaledVector_sub c z hzc hv hs, map_sub, hsE]
      abel
    rw [dist_eq_norm, e]
    have hvr : vectorSupNorm p (v - ∑ l, b l • uu l) < min δ0 (ε / 2 / (matrixSupNorm Th + 1)) := hlt
    have h1 : ‖evalRescaledVector p c z (infiniteMatrixMulVec p Th (v - ∑ l, b l • uu l))‖ ≤ ε / 2 := by
      refine (pi_norm_le_iff_of_nonneg hε2.le).2 fun i => (hbd _ hThr.1 i).trans ?_
      refine hThr.2.trans ?_
      have hv0 := op_vnorm_nonneg (v - ∑ l, b l • uu l)
      have hlt2 : vectorSupNorm p (v - ∑ l, b l • uu l) < ε / 2 / (matrixSupNorm Th + 1) :=
        lt_of_lt_of_le hvr (min_le_right _ _)
      calc matrixSupNorm Th * vectorSupNorm p (v - ∑ l, b l • uu l)
          ≤ (matrixSupNorm Th + 1) * vectorSupNorm p (v - ∑ l, b l • uu l) := by nlinarith
        _ ≤ (matrixSupNorm Th + 1) * (ε / 2 / (matrixSupNorm Th + 1)) := by gcongr
        _ = ε / 2 := by field_simp
    have h2 : ‖L (evalRescaledVector p c z (v - ∑ l, b l • uu l))‖ ≤ ε / 2 := by
      have hn : ‖evalRescaledVector p c z (v - ∑ l, b l • uu l)‖ < δ0 := by
        refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (op_vnorm_nonneg _)).2
          fun i => hbd _ hr i) (lt_of_lt_of_le hvr (min_le_left _ _))
      have := hδ (evalRescaledVector p c z (v - ∑ l, b l • uu l)) (by rwa [dist_zero_right])
      rw [map_zero, dist_zero_right] at this
      exact this.le
    calc _ ≤ ‖evalRescaledVector p c z (infiniteMatrixMulVec p Th (v - ∑ l, b l • uu l))‖ +
          ‖L (evalRescaledVector p c z (v - ∑ l, b l • uu l))‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := by ring
  have hΘT : Θ = senMatrixAt p c z Th := by
    funext i j
    have hsing : tendstoZeroCofinite p (Pi.single (j, (0 : Fin h →₀ ℕ)) (1 : ℂ_[p])) :=
      op_c0_fin {(j, 0)} (Set.finite_singleton _) fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        rw [Pi.single_apply, if_neg hx]
    have h1 := hD' _ hsing
    rw [infiniteMatrixMulVec_single] at h1
    have h2 : evalRescaledVector p c z (Pi.single (j, (0 : Fin h →₀ ℕ)) (1 : ℂ_[p])) = Pi.single j 1 := by
      have : (Pi.single (j, (0 : Fin h →₀ ℕ)) (1 : ℂ_[p]) : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) =
          constantCoeffVector (Pi.single j 1) := by
        funext x
        rcases x with ⟨i', M⟩
        unfold constantCoeffVector
        by_cases hM0 : M = 0 <;> by_cases hi : i' = j <;> simp [hM0, hi, Pi.single_apply]
      rw [this, evalRescaledVector_lift]
    rw [h2, ← hL, infiniteMatrixMulVec_single] at h1
    have := congrFun h1 i
    rw [← evalRescaledVector_col c z Th i j]
    exact this.symm
  refine ⟨⟨fun v w _ hvw => by rw [← hΘT]; exact hΘ v w hvw, fun v _ ε hε =>
    ⟨R, B'.repr v, fun l => B' l, fun l => ⟨c0_fin _, _, hu'd l⟩, ?_⟩⟩, fun v hv => ?_⟩
  · have : v - ∑ l, B'.repr v l • B' l = 0 := by rw [B'.sum_repr, sub_self]
    rw [this]
    simpa [vectorSupNorm] using hε
  · rw [← hΘT, hL]
    exact hD' v hv

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
