import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.TorsionFibres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.WeightRowsDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.KernelFromRows

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem seriesMatrixEval_oneSubSenMatrix_succ_level_atEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} (hMod : isSemilinearModuleData p H a U) (k : ℕ)
    (Th Th' : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hM : isNullColMatrix Th) (hM' : isNullColMatrix Th')
    (hD : isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th) (hD' : isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U (k + 1)) Th')
    (z : Fin h → ℂ_[p]) (hz : isLevelTorsionPoint p k z) :
    seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) = seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 (k + 1)) Th') := by
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hz' : isLevelTorsionPoint p (k + 1) z := fun j => by rw [pow_succ, pow_mul, hz j, one_pow]
  obtain ⟨ha1, hac⟩ := mod_cong p hMod (k + 1)
  have ho := torsionPointFixingSubgroup_open p hMod.1 (k + 1) ha1 hMod.2.1 hac
  have hle := torsionPointFixingSubgroup_le p H a (k + 1) ha1 hMod.2.1
  have hF := torsionPointFixingSubgroup_fixes p H a (k + 1) ha1 hMod.2.1
  have h1 := (senMatrix_at_torsion_point_atEveryPrime p hp3 H _ a U k z Th hMod hz ho hle (fun σ hσ =>
    ⟨(pow_dvd_pow _ k.le_succ).trans (hF σ hσ).1, fun i j => (pow_dvd_pow _ k.le_succ).trans ((hF σ hσ).2 i j)⟩)
    hM hD).1
  have h2 := (senMatrix_at_torsion_point_atEveryPrime p hp3 H _ a U (k + 1) z Th' hMod hz' ho hle hF hM' hD').1
  rw [seriesMatrixEval_oneSubSenMatrix_atEveryPrime p hp3 hp2 k Th hM z hz, seriesMatrixEval_oneSubSenMatrix_atEveryPrime p hp3 hp2 (k + 1) Th' hM' z hz',
    AbsoluteGrothendieck.SenOperatorDepthTwo.Top.derivEqOfAgreeOnOpen_holds p _ _ _ _ _ _ _ ho le_rfl (fun _ _ => rfl) h1 h2]

theorem foxFibresAtTorsionPoints_holds_atEveryPrime : AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime.foxFibresAtTorsionPoints p := by
  classical
  intro B c hp2 h b a U rh s π hOne hTw hX k Th hIsMat hDer z hz
  have hMod := hX.mod
  refine ⟨fun Th' hM' hD' => seriesMatrixEval_oneSubSenMatrix_succ_level_atEveryPrime p hp2 hMod k Th Th' hIsMat hM' hDer hD' z hz, fun hz0 hA => ?_⟩
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hz1 : ∀ j, ‖z j‖ < 1 := fun j => by
    have := AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ k (1 + z j) (hz j)
    rwa [add_sub_cancel_left] at this
  have hr : (seriesVectorEval p z fun i => seriesToPadicComplex p (rh i)) ≠ 0 := fun h0 => hz0 (funext fun j => by
    have h1 : evalPadicIntSeries p z (rh (π.symm j)) = 0 := congrFun h0 (π.symm j)
    rw [hX.val z hz1, π.apply_symm_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hX.sne _))
  obtain ⟨ψ, hψb⟩ := char_exists p hX.free k (fun j => 1 + z j) hz
  have hzψ : z = fun j => (ψ.1 (b j) : ℂ_[p]) - 1 := by
    funext j
    rw [hψb j]
    ring
  subst hzψ
  set e := fun j => (ψ.1 (b j) : ℂ_[p]) - 1 with he
  have hψ1 : ψ.1 ≠ 1 := fun h1 => hz0 (funext fun j => by simp [he, h1])
  have hIsChar : IsPPowerOrderChar p ⊤ ψ.1 := ⟨ψ.2.1, k, ψ.2.2⟩
  obtain ⟨H1, hH1o, -, hK1, φ, ks, hφZ, hφB, hφtw, hcard⟩ := hTw ψ.1 hIsChar hψ1
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p B.H0 a k ha1 hMod.2.1 ⊓ H1 with hHzdef
  have hHzH : Hz ≤ B.H0 := fun σ hσ => torsionPointFixingSubgroup_le p B.H0 a k ha1 hMod.2.1 hσ.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := by
    rw [hHzdef, Subgroup.coe_inf]
    exact (torsionPointFixingSubgroup_open p hMod.1 k ha1 hMod.2.1 hac).inter hH1o
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := fun σ hσ =>
    torsionPointFixingSubgroup_fixes p B.H0 a k ha1 hMod.2.1 σ hσ.1
  have hKz : actionPreservesSubgroup p c.ρ Hz (⊤ : Subgroup c.F) := fun σ _ u => by simp
  have hDz := (senMatrix_at_torsion_point_atEveryPrime p hp3 B.H0 Hz a U k e Th hMod hz hHzo hHzH hHzF hIsMat hDer).1
  have hrows := vecMul_fibreMatrix_rows c.ρ (⊤ : Subgroup c.F) b ψ.1 ψ.2.1 k ψ.2.2 Hz hHzH hKz U
    (fun σ _ φ' hφ' j => hX.foxCrossedHomCondition σ ψ.1 hIsChar φ' hφ' j) (fun σ hσ => (hHzF σ hσ).1)
    (fun σ hσ v h => hK1.2 σ hσ.2 v h)
  have hH2 : IsOpen ((Hz ⊓ H1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hHzo.inter hH1o
  have hj : ∀ (φ' : (⊤ : Subgroup c.F) → ℂ_[p]) (n : ℤ), φ' ∈ crossedHomSubmodule p ⊤ ψ.1 →
      (∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H1 → twistedEquivarianceDefect p c.ρ ⊤ σ n φ' ∈ coboundarySubmodule p ⊤ ψ.1) →
      e ᵥ* Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) e Th) = 0 ∧ ∃ β : ℂ_[p],
        (fun i => φ' (b i)) ᵥ* Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) e Th) =
          (n : ℂ_[p]) • (fun i => φ' (b i)) + β • e := fun φ' n h1 h2 => by
    obtain ⟨cc, hcc⟩ := hrows.2 φ' n H1 h1 h2
    exact vecMul_derivative_of_weight_row_atEveryPrime p hp3 hHzo hDz e (fun i => φ' (b i)) n hH2 cc hrows.1 hcc
  have hg : 2 ≤ c.g := c.hyp.1.2.2.2.2.2
  have j0 : Fin (2 * c.g - 2) := ⟨0, by omega⟩
  choose β hβ using fun j => (hj (φ j) (ks j) (hφZ j).1 fun σ hσ => hφtw σ hσ j).2
  have hpsi := AbsoluteGrothendieck.FreeProPHodgeTateWeights.locallyConstant_char_sub_one_mem_crossedHomSubmodule (⊤ : Subgroup c.F) ψ.1 ψ.2.1
  have i0 : Fin c.n := ⟨0, by rw [hOne.1]; exact Nat.one_pos⟩
  rw [seriesMatrixEval_oneSubSenMatrix_atEveryPrime p hp3 hp2 k Th hIsMat e hz] at hA ⊢
  refine rank_one_sub_sq_le_and_mulVec_mem_line hX.card (by omega) _ _ e (fun j i => φ j (b i)) ks β hr (fun cf t hcf => ?_) ?_ (fun j => ?_)
    (fun j => (hφZ j).2.2) hcard (hj (φ j0) (ks j0) (hφZ j0).1 fun σ hσ => hφtw σ hσ j0).1 hβ hA
  · have hΦZ : (∑ j, cf j • φ j) ∈ crossedHomSubmodule p ⊤ ψ.1 :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hφZ j).1
    have hvals : ∀ i, ((-t) • fun v => (ψ.1 v : ℂ_[p]) - 1) (b i) = (∑ j, cf j • φ j) (b i) := by
      intro i
      have h := congrFun hcf i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
      show (-t) * e i = _
      linear_combination -h
    have huniq := ((free_basis_exists_homs p c.F ⊤ h b isOpen_univ hX.free).2.2 ψ.1 hIsChar
      (fun i => (∑ j, cf j • φ j) (b i))).unique ⟨hΦZ, fun i => rfl⟩ ⟨Submodule.smul_mem _ (-t) hpsi, hvals⟩
    have h0 : cf = 0 := hφB cf (by rw [huniq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    refine ⟨h0, ?_⟩
    simp only [h0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hcf
    exact (smul_eq_zero.1 hcf).resolve_right hz0
  · have h1 := hX.cusp ψ.1 hIsChar _ hpsi i0
    simp only [hX.triv, Units.val_one, sub_self] at h1
    exact neg_eq_zero.1 h1.symm
  · have h1 := hX.cusp ψ.1 hIsChar _ (hφZ j).1 i0
    rw [(hφZ j).2.1] at h1
    exact neg_eq_zero.1 h1.symm

end

end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
