import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.TraceOnFreeCover
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.ColumnIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.SenMatrixRows
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Weights.WeightsExistence

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces Polynomial Matrix

noncomputable section
open scoped Classical
variable (p : ℕ) [Fact p.Prime]

theorem exists_hasCohomologyWeights_senMatrix_trace_atEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th
    (hUp : FreeCoverSenDerivativeDataAtEveryPrime p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th)
    (ψ : V →* ℂ_[p]ˣ) (hlc : IsLocallyConstant ψ) (hψn : ∀ v, ψ v ^ (p ^ n) = 1) :
    ∃ (m : ℕ) (ks : Fin m → ℤ), HasCohomologyWeights p ρ V ψ m ks ∧
      Matrix.trace (Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hG.1 n)
          (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th)) =
        ∑ i, ((ks i : ℤ) : ℂ_[p]) + ((d : ℂ_[p]) - ((m : ℂ_[p]) + if ∀ v, ψ v = 1 then 0 else 1)) := by
  have hZR : CrossedHomRelationDescent p := crossedHomQuotient_holds p
  have hCol : Col_Cut_atEveryPrime p := columnIdentity_holds_atEveryPrime p
  have hL := hUp.1
  have hVo : IsOpen (V : Set F) := hUp.2.1
  have hF := hUp.2.2.1
  have hpr : Continuous pr := hL.2.2.1
  have hsurj : Function.Surjective pr := hL.2.2.2.1
  have hker : ∀ v : Ph, pr v = 1 ↔ v ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen := hL.2.2.2.2.2.1
  have hcomm : ∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v) := hL.2.2.2.2.2.2.2.1
  have hψ : IsPPowerOrderChar p V ψ := ⟨hlc, n, hψn⟩
  have hVto : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hVo.preimage hpr
  obtain ⟨Hz, hHzo, hyp181, hKt, hu, hrow⟩ :=
    senMatrix_rows_freeCover_atEveryPrime p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th hUp ψ hlc hψn
  have hKV : PreservesSubgroupChar p ρ Hz V ψ := preservesSubgroupChar_of_comap ρ ρt pr hsurj hcomm V ψ Hz hKt
  obtain ⟨m, ks, hW⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.CohomologyWeightsExistence.exists_hasCohomologyWeights_of_preservesSubgroupChar_atEveryPrime p H0 F ρ hG V hVo ψ hψ ⟨Hz, hHzo, hyp181, hKV⟩
  refine ⟨m, ks, hW, ?_⟩
  obtain ⟨HW, hHWo, hyp178, hKW, φ, hφZ, hind, hspan, htw⟩ := hW
  obtain ⟨my, y, hTy, hann⟩ := hCol H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th hUp ψ hlc hψn
  have hZRc := hZR F Ph pr (AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen) hpr hsurj hker V hVo ψ hψ
  have hA1 := ((free_basis_exists_homs p) Ph (V.comap pr) d gt hVto hF).2.2 (ψ.comp (comapProjection pr V))
    ⟨hlc.comp_continuous (comapProjection_continuous pr hpr V), n, fun v => hψn _⟩
  have hpsi := locallyConstant_char_sub_one_mem_crossedHomSubmodule V ψ hlc
  have hR : ∀ φ' ∈ crossedHomSubmodule p V ψ, ∀ r : V.comap pr, (r : Ph) ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen →
      (φ' ∘ comapProjection pr V) r = 0 := by
    intro φ' hφ' r hr
    have h1 : comapProjection pr V r = 1 := Subtype.ext ((hker r).2 hr)
    simp only [Function.comp_apply, h1]
    exact crossedHom_apply_one hφ'
  have hann0 : ∀ φ' ∈ crossedHomSubmodule p V ψ, ∀ t, (fun j => φ' (comapProjection pr V (gt j))) ⬝ᵥ y t = 0 :=
    fun φ' hφ' t => ((hann _ (hZRc.1 φ' hφ')).1 (hR φ' hφ')) t
  have hw' : ∀ i, ∃ b : ℂ_[p], (fun j => φ i (comapProjection pr V (gt j))) ᵥ*
        Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hG.1 n) (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th) =
      ((ks i : ℤ) : ℂ_[p]) • (fun j => φ i (comapProjection pr V (gt j))) +
        b • (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) := by
    intro i
    exact hrow (φ i ∘ comapProjection pr V) (hZRc.1 _ (hφZ i)) (ks i) HW hHWo (fun σ hσ => by
      rw [twistedEquivarianceDefect_comp_comapProjection ρ ρt pr hcomm V σ (ks i) (φ i)]
      exact coboundary_comp_comapProjection_mem pr V ψ (htw σ hσ i))
  choose b hb using hw'
  rw [trace_matrix_of_fixed_columns _ y hTy (fun i j => φ i (comapProjection pr V (gt j)))
    (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) (fun i => ((ks i : ℤ) : ℂ_[p])) b
    (fun i t => hann0 (φ i) (hφZ i) t) (fun t => hann0 _ hpsi t) hb hu
    (pulledBackRows_independent pr hsurj V ψ gt φ hφZ hind hpsi hZRc.1 hA1)
    (pulledBackRows_span_annihilator pr V ψ gt φ y hspan hA1 (fun φ' hφ' h => hZRc.2 φ' hφ' ((hann φ' hφ').2 h)))]
  by_cases hψ1 : ∀ v, ψ v = 1
  · have hu0 : (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) = 0 := by
      funext j
      simp [hψ1]
    rw [if_pos hu0, if_pos hψ1]
  · have hu0 : (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) ≠ 0 := fun h =>
      hψ1 (gt_u_zero p pr hsurj V ψ gt hA1 (hZRc.1 _ hpsi) h)
    rw [if_neg hu0, if_neg hψ1]

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
