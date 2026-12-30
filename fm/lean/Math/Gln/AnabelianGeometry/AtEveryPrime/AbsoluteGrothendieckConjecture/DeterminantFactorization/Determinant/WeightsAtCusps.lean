import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.WeightsAtCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SenOperatorExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_cusp_values_eq_sum_weights_sub_atEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hyp : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) :
    ∃ (w : ℤ) (φ : Fin n → ℂ_[p] → ℂ_[p]), (∀ e, φ e 1 = 0) ∧
      ∀ (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (r : ℕ) (ks : Fin r → ℤ), IsPPowerOrderChar p ⊤ ψ →
        HasCohomologyWeights p ρ ⊤ ψ r ks →
        ∑ e, φ e (ψ ⟨x e, Subgroup.mem_top _⟩ : ℂ_[p]) = ((∑ i, ks i - w : ℤ) : ℂ_[p]) := by
  classical
  have hU := (uniformWeightsOfCuspSupport_holds_atEveryPrime p H0 F ρ g n α β x hyp hZ).1
  choose e he he1 _ using hyp.2.2
  obtain ⟨κ, hκ⟩ := hU 1 le_rfl e he he1
  have hK1 : PreservesSubgroupChar p ρ H0 ⊤ 1 :=
    ⟨fun σ _ u => ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩, fun σ _ v h => by
      simp only [MonoidHom.one_apply, Units.val_one]
      exact (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p)).map_one.symm⟩
  obtain ⟨r1, ks1, hW1⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.exists_hasCohomologyWeights₂_atEveryPrime p H0 F ρ hyp.1 ⊤ isOpen_univ 1 isPPowerOrderChar_top_one
    ⟨H0, hyp.1.2.1, le_rfl, hK1⟩
  refine ⟨∑ i, ks1 i, fun c => cuspWeightFunction κ c, fun c => cuspWeightFunction_one κ c, ?_⟩
  intro ψ r ks hψ hW
  obtain ⟨hlc, n0, hn0⟩ := hψ
  set M := characterKerInAmbient ⊤ ψ with hM
  have hMo : IsOpen (M : Set F) := characterKerInAmbient_open isOpen_univ hlc
  have hMn : M.Normal := ⟨fun u hu v => characterKerInAmbient_normal ⊤ ψ v (Subgroup.mem_top v) u hu⟩
  have hψM : ∀ v : (⊤ : Subgroup F), (v : F) ∈ M → ψ v = 1 := fun v hv => (characterKerInAmbient_mem ⊤ ψ v).1 hv
  have : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd_atEveryPrime (p := p) ρ hyp.1 M hMo
  obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists_atEveryPrime p H0 F ρ hyp.1 M hMo
  obtain ⟨H, hHo, -, hKC, -⟩ := id hW
  have hK' : actionPreservesSubgroup p ρ H M := by
    intro σ hσ u
    have hm := hKC.2 σ hσ ⟨u, Subgroup.mem_top _⟩ (Subgroup.mem_top _)
    rw [characterKerInAmbient_mem ⊤ ψ ⟨ρ σ u, Subgroup.mem_top _⟩, characterKerInAmbient_mem ⊤ ψ ⟨u, Subgroup.mem_top _⟩,
      ← Units.val_eq_one, ← Units.val_eq_one (a := ψ ⟨u, Subgroup.mem_top _⟩), hm]
    exact map_eq_one_iff (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p)) (RingHom.injective _)
  have hpψ := pj_eq_sum_cohomology_weights ρ ψ ⟨hlc, n0, hn0⟩ M hMo hMn hψM Th hTh H hHo hK' hW
  have hp1 := pj_eq_sum_cohomology_weights ρ 1 isPPowerOrderChar_top_one M hMo hMn (fun _ _ => rfl) Th hTh H hHo hK' hW1
  have hex : ∀ c, ∃ m : ℕ, (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) ^ p ^ m = 1 := fun c =>
    ⟨n0, by rw [← Units.val_pow_eq_pow_val, hn0, Units.val_one]⟩
  have hφc : ∀ c, cuspWeightFunction κ c (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) =
      κ c (AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1.rootPowerSubOne p (Nat.find (hex c) + 1) (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) 1) :=
    fun c => by rw [cuspWeightFunction, dif_pos (hex c)]
  have key := hκ ⊤ M isOpen_univ hMo hMn le_top ψ hψM Th hTh
    (fun c => AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1.rootPowerSubOne p (Nat.find (hex c) + 1) (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) 1) ?_
  · rw [hpψ, hp1] at key
    simp only [hφc]
    push_cast
    rw [key]
    ring
  · intro c a
    have : Subsingleton (F ⧸ (⊤ : Subgroup F)) := QuotientGroup.subsingleton_quotient_top
    let _ : Unique (F ⧸ (⊤ : Subgroup F)) := Unique.mk' _
    have ec : ∀ (q z : F) (hv : q⁻¹ * z * q ∈ (⊤ : Subgroup F)),
        ψ ⟨q⁻¹ * z * q, hv⟩ = ψ ⟨z, Subgroup.mem_top z⟩ := by
      intro q z hv
      have h : (⟨q⁻¹ * z * q, hv⟩ : (⊤ : Subgroup F)) =
          (⟨q, Subgroup.mem_top q⟩)⁻¹ * ⟨z, Subgroup.mem_top z⟩ * ⟨q, Subgroup.mem_top q⟩ := rfl
      rw [h, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
    have hζ : (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) ^ (p ^ (Nat.find (hex c) + 1)) = 1 := by
      rw [pow_succ, pow_mul, Nat.find_spec (hex c), one_pow]
    have : Fact (1 < p ^ (Nat.find (hex c) + 1)) :=
      ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
    have h1 : (ψ ⟨e c (Multiplicative.ofAdd 1), Subgroup.mem_top _⟩ : ℂ_[p]) =
        (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) ^ (1 : ZMod (p ^ (Nat.find (hex c) + 1))).val := by
      rw [ZMod.val_one, pow_one]
      simp only [he1 c]
    rw [finsum_unique, dif_pos (Subgroup.mem_top _), AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1.rootPowerSubOne_apply, Units.val_inv_eq_inv_val, ec,
      AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1.character_padic_pow_eq_root_pow p ψ M hMo hψM (e c) (he c) _ _ hζ 1 h1 a]

end

end AbsoluteGrothendieck.DeterminantFactorization.De
