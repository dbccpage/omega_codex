import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.WeightOnePart
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.DerivativeBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.DeterminantFactorization.Hi

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem hc_th_atEveryPrime {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (hS : SurfSys p ⊤ g a b)
    (h2 : AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) (hW : OnlyWeightsZeroOne p ρ) (V0 : Subgroup F) (hV0 : IsOpen (V0 : Set F)) :
    ∃ c : ℝ, ∀ (k : ℕ) (V : Subgroup F),
    (∀ v, v ∈ V ↔ v ∈ V0 ∧ ∀ l, AbH p ρ V0 l → (p : ℤ_[p]) ^ k ∣ l v) → IsOpen (V : Set F) ∧
      ∀ φ ∈ ContinuousPadicComplexHoms p V, ∀ D : ℝ, (∀ v, ‖φ v‖ ≤ D) → ∃ φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1),
        φ - φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 0) ∧ ∀ v, ‖φ1 v‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * D := by
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, -, hP, hFr, hprc, hsur, -, -, hAct, heq, -⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 h2
  have hB : IsFreeProPContinuousActionAtEveryPrime p H0 Ph ρt (AbsoluteGrothendieck.SenOperatorDepthTwo.surfaceBasisTop gen) := ⟨hG.1, hG.2.1, hP, hFr, hAct⟩
  have : Finite (F ⧸ V0) := V0.quotient_finite_of_isOpen hV0
  have : V0.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (V0.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V0.normalCore_isClosed (V0.isClosed_of_isOpen hV0))
  obtain ⟨T, hT⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence.ext_main_atEveryPrime p hG.1 Ph (ac p ρt)
  obtain ⟨c, hc⟩ := hc_bound_atEveryPrime hB T hT (V0.normalCore.comap pr) inferInstance (hNo.preimage hprc)
  refine ⟨c, fun k V hV => ?_⟩
  obtain ⟨hNo, hb⟩ := hc k
  have hNV : nrm_N p (V0.normalCore.comap pr) k ≤ V.comap pr := fun v hv =>
    (hV (pr v)).2 ⟨V0.normalCore_le hv.1, fun l hl => hv.2 (fun x => l (pr x))
      ⟨hl.1.1.comp hprc.continuousOn fun x hx => V0.normalCore_le hx, fun x hx y hy => by
        simp only [map_mul]
        exact hl.1.2 _ (V0.normalCore_le hx) _ (V0.normalCore_le hy)⟩⟩
  have hUo : IsOpen (V.comap pr : Set Ph) := Subgroup.isOpen_mono hNV hNo
  have hVo : IsOpen (V : Set F) := (hprc.isClosedMap.isQuotientMap hprc hsur).isOpen_preimage.1 hUo
  let up : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V.comap pr → ℂ_[p]) :=
    LinearMap.funLeft ℂ_[p] ℂ_[p] fun u => ⟨pr u, u.2⟩
  have upv : ∀ (φ : V → ℂ_[p]) (u : V.comap pr), up φ u = φ ⟨pr u, u.2⟩ := fun _ _ => rfl
  have uph : ∀ φ ∈ ContinuousPadicComplexHoms p V, up φ ∈ ContinuousPadicComplexHoms p (V.comap pr) := fun φ hφ =>
    ⟨hφ.1.comp ((hprc.comp continuous_subtype_val).subtype_mk _), fun u v => by
      rw [upv, upv, upv, ← hφ.2]
      exact congrArg φ (Subtype.ext (map_mul pr _ _))⟩
  refine ⟨hVo, fun φ hφ D hD => ?_⟩
  obtain ⟨H, hHo, hH0, hK, hdec⟩ := hG.2.2.2.2.2 V hVo
  obtain ⟨n, a, ψ, w, hψ, rfl⟩ := hdec φ hφ
  have eig : ∀ i, T (hi_x _ (up (ψ i))) = (w i : ℂ_[p]) • hi_x _ (up (ψ i)) := fun i => by
    refine AbsoluteGrothendieck.SenOperatorOnFunctions.Top.weightVectorIsEigenvector_holds_atEveryPrime p hG.1 Ph _ T hT _ (hb _ (hi_x_pol hUo hNV (uph _ (hψ i).1))).1 H (w i) hHo
      fun σ hσ y => ?_
    have e : ac p ρt σ y = ρt ⟨σ, hH0 hσ⟩ y := dif_pos (hH0 hσ)
    have k1 : ρt ⟨σ, hH0 hσ⟩ y ∈ V.comap pr ↔ y ∈ V.comap pr := by
      rw [Subgroup.mem_comap, heq]
      exact hK ⟨σ, hH0 hσ⟩ hσ (pr y)
    rw [e]
    by_cases hy : y ∈ V.comap pr
    · rw [hi_x_in _ hy, hi_x_in _ (k1.2 hy), upv, upv]
      exact (congrArg (ψ i) (Subtype.ext (heq _ y))).trans
        ((hψ i).2 ⟨σ, hH0 hσ⟩ hσ ⟨pr y, hy⟩ ((hK ⟨σ, hH0 hσ⟩ hσ (pr y)).2 hy))
    · rw [hi_x_out _ hy, hi_x_out _ fun h => hy (k1.1 h), AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_zero, mul_zero]
  have cas : ∀ i, ψ i = 0 ∨ w i = 0 ∨ w i = 1 := fun i =>
    or_iff_not_imp_left.2 fun h => hW V H (w i) (ψ i) hVo hHo hH0 h (hψ i)
  have e0 : (fun u => ∑ i, a i * ψ i u) = ∑ i, a i • ψ i := by funext u; simp
  refine ⟨∑ i, a i • (w i : ℂ_[p]) • ψ i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_, ?_, fun v => ?_⟩
  · rcases cas i with h | h | h
    · simp [h]
    · simp [h]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H, hHo, hH0, h ▸ hψ i⟩)
  · rw [e0, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases cas i with h | h | h
    · simp [h]
    · simpa [h] using Submodule.smul_mem _ (a i) (Submodule.subset_span (R := ℂ_[p]) (s := HomsOfWeight₂ p ρ V 0)
        ⟨H, hHo, hH0, h ▸ hψ i⟩)
    · simp [h]
  · obtain ⟨v, hv⟩ := v
    obtain ⟨y, rfl⟩ := hsur v
    have hy : y ∈ V.comap pr := hv
    have := (hb _ (hi_x_pol hUo hNV (uph _ hφ))).2 D (fun y => by
      by_cases hy : y ∈ V.comap pr
      · rw [hi_x_in _ hy]; exact hD _
      · rw [hi_x_out _ hy, norm_zero]; exact (norm_nonneg _).trans (hD 1)) y
    rw [e0, map_sum, map_sum, map_sum] at this
    simp only [map_smul, eig, Finset.sum_apply, Pi.smul_apply, hi_x_in _ hy, upv] at this
    simpa using this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
