import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.JetDetermination
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch
  AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem jet_derivative_entry_eq_atEveryPrime (hp2 : 2 ≤ p) {h : ℕ} (hR : 0 < h) {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)}
    (hM : isSemilinearModuleData p H a U) (Θ : Fin (h * (h + 1)) → Fin (h * (h + 1)) → ℂ_[p])
    (hΘ : ∀ x y, hasSenDerivAt p H (firstJetAction a U) x y → y = infiniteMatrixMulVec p Θ x) (n : ℕ)
    (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]) (hTh : isNullColMatrix Th)
    (hD : isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U n) Th) (x y : Fin (h * (h + 1))) :
    Θ x y = Th (jetBasisIndex x) (jetBasisIndex y) * sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex y).2.degree *
      (sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹ := by
  classical
  have hp3 : 2 ≤ p := two_le_prime_of_two_le_atEveryPrime hp2
  have hc : sharpRootEpsilonSubOneAtEveryPrime p hp2 n ≠ 0 := sharpRootEpsilonSubOne_ne_atEveryPrime p hp3 n
  set c := sharpRootEpsilonSubOneAtEveryPrime p hp2 n with hcdef
  set b := jetBasisIndex (R := h) y with hb
  set e : Fin h × (Fin h →₀ ℕ) → ℂ_[p] := Pi.single b 1 with he
  have he0 : tendstoZeroCofinite p e := by
    unfold tendstoZeroCofinite
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.2
      ((Set.finite_singleton b).subset fun b' hb' => ?_))
    by_contra hne
    exact hb' (by rw [he, Pi.single_eq_of_ne (Set.mem_singleton_iff.not.1 hne)])
  have hpin := congrFun (firstJetMap_infiniteMatrixMulVec_atEveryPrime hp2 hR hM Θ hΘ n Th hTh hD e he0) x
  rw [firstJetMap_apply] at hpin
  have hL : infiniteMatrixMulVec p Th e (jetBasisIndex x) = Th (jetBasisIndex x) b := by
    unfold infiniteMatrixMulVec
    rw [tsum_eq_single b fun b' hb' => by rw [he, Pi.single_eq_of_ne hb', mul_zero]]
    rw [he, Pi.single_eq_same, mul_one]
  have hRt : infiniteMatrixMulVec p Θ (firstJetMap c e) x = Θ x y * (c ^ b.2.degree)⁻¹ := by
    unfold infiniteMatrixMulVec
    rw [tsum_eq_single y fun x' hx' => by
      rw [firstJetMap_apply, he, Pi.single_eq_of_ne (fun h' => hx' (jetBasisIndex_inj h')), zero_mul,
        mul_zero]]
    rw [firstJetMap_apply, he, ← hb, Pi.single_eq_same, one_mul]
  rw [hL, hRt] at hpin
  have hcb : c ^ b.2.degree ≠ 0 := pow_ne_zero _ hc
  have hcx : c ^ (jetBasisIndex (R := h) x).2.degree ≠ 0 := pow_ne_zero _ hc
  calc Θ x y = Θ x y * (c ^ b.2.degree)⁻¹ * c ^ b.2.degree := (inv_mul_cancel_right₀ hcb _).symm
    _ = Th (jetBasisIndex x) b * (c ^ (jetBasisIndex (R := h) x).2.degree)⁻¹ * c ^ b.2.degree := by
      rw [← hpin]
    _ = _ := by ring

theorem jetOfDerivIsDeriv_holds_atEveryPrime : jetOfDerivIsDerivAtEveryPrime p := by
  intro hp2 h H a U n Th hM hTh hD
  rcases Nat.eq_zero_or_pos h with rfl | hR
  · have hE : IsEmpty (nonemptyWordLe 0 2) := ⟨fun w => by
      obtain ⟨w, h1, -⟩ := w
      cases w with
      | nil => simp at h1
      | cons x _ => exact x.elim0⟩
    refine ⟨fun v w _ _ => funext fun i => hE.elim i, fun v _ ε hε =>
      ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩⟩
    simp only [vectorSupNorm]
    rw [Real.iSup_of_isEmpty]
    exact hε
  · have hp3 : 2 ≤ p := two_le_prime_of_two_le_atEveryPrime hp2
    have hc : sharpRootEpsilonSubOneAtEveryPrime p hp2 n ≠ 0 := sharpRootEpsilonSubOne_ne_atEveryPrime p hp3 n
    obtain ⟨Θ, hΘ⟩ := exists_matrix_senDeriv_firstJetAction_atEveryPrime hp2 hR hM n Th hD
    have hne : Nonempty (Fin (h * (h + 1))) := ⟨⟨0, Nat.mul_pos hR (Nat.succ_pos h)⟩⟩
    have hDer : isSenDerivMatrix p H (firstJetAction a U) Θ := by
      refine ⟨fun v w _ hvw => hΘ v w hvw, fun y0 _ ε hε => ?_⟩
      obtain ⟨K, hKd⟩ : ∃ K : ℝ, 1 + ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 n‖⁻¹ = K := ⟨_, rfl⟩
      have hK : 0 < K := by rw [← hKd]; positivity
      obtain ⟨k, a', u, hu, hlt⟩ := hD.2 (firstJetLift (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) y0)
        (firstJetLift_c0 _ y0) (ε / K) (div_pos hε hK)
      refine ⟨k, a', fun l => firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) (u l),
        fun l => ⟨tendsto_cofinite_zero_of_finite p _, ?_⟩, ?_⟩
      · obtain ⟨w, hw⟩ := (hu l).2
        exact ⟨_, hasSenDerivAt_firstJetMap_atEveryPrime hp2 hR hM n (hu l).1 hw⟩
      · have hJ : y0 - ∑ l, a' l • firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) (u l) =
            firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) (firstJetLift (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) y0 - ∑ l, a' l • u l) := by
          rw [map_sub, map_sum, firstJetMap_lift hc]
          simp only [map_smul]
        rw [hJ]
        have hc0 : tendstoZeroCofinite p (firstJetLift (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) y0 - ∑ l, a' l • u l) := by
          have t1 := (firstJetLift_c0 (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) y0).sub
            (tendsto_finsetSum Finset.univ fun l _ => ((hu l).1).const_mul (a' l))
          unfold tendstoZeroCofinite
          convert t1 using 1
          · funext b
            simp [Finset.sum_apply]
          · simp
        calc vectorSupNorm p (firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 n)
              (firstJetLift (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) y0 - ∑ l, a' l • u l))
            ≤ K * vectorSupNorm p (firstJetLift (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) y0 - ∑ l, a' l • u l) := by
              unfold vectorSupNorm
              refine ciSup_le fun x => ?_
              rw [← hKd]
              exact firstJetMap_le _ hc0 x
          _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt hK
          _ = ε := by field_simp
    set e := Equiv.ofBijective _ (jetCoordWord_bij (h := h))
    have hfe : ∀ x, e.symm (jetCoordWord x) = x := fun x => e.symm_apply_apply x
    have hV : ∀ σ i i', firstJetAction a U σ (e.symm i) (e.symm i') =
        repMatrixComplexPadic p (foxJetMatrix p a U) σ i i' := by
      intro σ i i'
      obtain ⟨x, rfl⟩ := jetCoordWord_bij.2 i
      obtain ⟨y, rfl⟩ := jetCoordWord_bij.2 i'
      rw [hfe, hfe, g4b_V]
    have key := g1_deriv p e.symm H (repMatrixComplexPadic p (foxJetMatrix p a U)) (firstJetAction a U) Θ hV hDer
    convert key using 1
    funext w w'
    obtain ⟨x, rfl⟩ := jetCoordWord_bij.2 w
    obtain ⟨y, rfl⟩ := jetCoordWord_bij.2 w'
    rw [hfe, hfe, jet_derivative_entry_eq_atEveryPrime p hp2 hR hM Θ hΘ n Th hTh hD x y]
    obtain ⟨⟨l, t⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j, t'⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [jetBasisIndex_eq, jetBasisIndex_eq]
    have hd0 : (0 : Fin h →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
    cases t using Fin.cases with
    | zero =>
      cases t' using Fin.cases with
      | zero =>
        rw [foxJetOfDeriv_singleton_singleton p _ Th (g4b_ψ0 l) (g4b_ψ0 j)]
        simp [jetMultiIndex_zero, hd0]
      | succ m =>
        rw [foxJetOfDeriv_singleton_pair p _ Th (g4b_ψ0 l) (g4b_ψs j m)]
        simp only [jetMultiIndex_zero, jetMultiIndex_succ, hd0, Finsupp.degree_single, pow_zero,
          pow_one, inv_one, mul_one]
        ring
    | succ k =>
      cases t' using Fin.cases with
      | zero =>
        rw [foxJetOfDeriv_pair_singleton p _ Th (g4b_ψs l k) (g4b_ψ0 j)]
        simp only [jetMultiIndex_zero, jetMultiIndex_succ, hd0, Finsupp.degree_single, pow_zero,
          pow_one, mul_one]
        rw [div_eq_mul_inv]
      | succ m =>
        rw [foxJetOfDeriv_pair_pair p _ Th (g4b_ψs l k) (g4b_ψs j m)]
        simp only [jetMultiIndex_succ, Finsupp.degree_single, pow_one]
        field_simp

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
