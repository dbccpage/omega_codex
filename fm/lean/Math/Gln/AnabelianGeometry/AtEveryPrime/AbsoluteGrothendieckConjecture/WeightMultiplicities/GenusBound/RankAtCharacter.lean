import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.GenusBound.RankAtCharacter
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces Polynomial Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rankAtMostOneAtCharacter_holds_atEveryPrime : RankAtMostOneAtCharacterAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e V d gt H a U n Th hUp S hWt ψ hlc hψn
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
  obtain ⟨hS, hcard⟩ := hWt ψ hψ m ks hW
  refine ⟨hu, ?_⟩
  obtain ⟨HW, hHWo, hyp178, hKW, φ, hφZ, hind, hspan, htw⟩ := hW
  obtain ⟨my, y, hTy, hann⟩ :=
    AbsoluteGrothendieck.SenOperatorClosedSurface.Top.freeCover_columnIdentity_atEveryPrime p H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th hUp ψ hlc hψn
  have hZRc := crossedHomQuotient_holds p F Ph pr (AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen) hpr hsurj hker V hVo ψ hψ
  have hA1 := ((free_basis_exists_homs p) Ph (V.comap pr) d gt hVto hF).2.2 (ψ.comp (comapProjection pr V))
    ⟨hlc.comp_continuous (comapProjection_continuous pr hpr V), n, fun v => hψn _⟩
  have hw : ∀ i, ∃ b : ℂ_[p], (fun j => φ i (comapProjection pr V (gt j))) ᵥ*
        Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hG.1 n) (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th) =
      ((ks i : ℤ) : ℂ_[p]) • (fun j => φ i (comapProjection pr V (gt j))) +
        b • (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) := by
    intro i
    exact hrow (φ i ∘ comapProjection pr V) (hZRc.1 _ (hφZ i)) (ks i) HW hHWo (fun σ hσ => by
      rw [twistedEquivarianceDefect_comp_comapProjection ρ ρt pr hcomm V σ (ks i) (φ i)]
      exact coboundary_comp_comapProjection_mem pr V ψ (htw σ hσ i))
  choose b hb using hw
  have hsp := pulledBackRows_span_annihilator pr V ψ gt φ y hspan hA1
    (fun φ' hφ' h => hZRc.2 φ' hφ' ((hann φ' hφ').2 h))
  generalize Matrix.of (senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hG.1 n)
    (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th) = T at hu hTy hb ⊢
  have hu1 : ψ = 1 → (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) = 0 := by
    intro h1
    funext j
    simp [h1]
  generalize (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) = u at hu hb hsp hu1
  obtain ⟨w, hwdef⟩ : ∃ w : Fin m → Fin d → ℂ_[p],
      w = fun (i : Fin m) (j : Fin d) => φ i (comapProjection pr V (gt j)) := ⟨_, rfl⟩
  replace hb : ∀ i, w i ᵥ* T = ((ks i : ℤ) : ℂ_[p]) • w i + b i • u := by
    intro i
    rw [hwdef]
    exact hb i
  replace hsp : ∀ v : Fin d → ℂ_[p], (∀ t, v ⬝ᵥ y t = 0) →
      ∃ (c : Fin m → ℂ_[p]) (a : ℂ_[p]), v = ∑ i, c i • w i + a • u := by
    rw [hwdef]
    exact hsp
  clear hwdef
  obtain ⟨v0, hv0T, hu0, h0⟩ : ∃ v0 : Fin d → ℂ_[p],
      (∀ v ∈ Submodule.span ℂ_[p] {v0}, v ᵥ* T ∈ Submodule.span ℂ_[p] {v0}) ∧
      u ∈ Submodule.span ℂ_[p] {v0} ∧ ∀ i, ks i = 0 → w i ∈ Submodule.span ℂ_[p] {v0} := by
    by_cases h1 : ψ = 1
    · have hu0 := hu1 h1
      rw [if_pos h1] at hcard
      by_cases hex : ∃ i0, ks i0 = 0
      · obtain ⟨i0, hi0⟩ := hex
        refine ⟨w i0, fun v hv => ?_, by rw [hu0]; exact Submodule.zero_mem _, fun i hi => ?_⟩
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
          rw [smul_vecMul, hb i0, hi0, hu0]
          simp
        · have : i = i0 := Finset.card_le_one.1 hcard i (by simp [hi]) i0 (by simp [hi0])
          rw [this]
          exact Submodule.mem_span_singleton_self _
      · refine ⟨0, fun v hv => ?_, by rw [hu0]; exact Submodule.zero_mem _,
          fun i hi => absurd ⟨i, hi⟩ hex⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
        simp
    · rw [if_neg h1] at hcard
      refine ⟨u, fun v hv => ?_, Submodule.mem_span_singleton_self _, fun i hi => ?_⟩
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
        rw [smul_vecMul, hu]
        simp
      · exfalso
        have := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
        exact Finset.notMem_empty i (this ▸ (by simp [hi]))
  exact rank_le_one_of_vecMul_mem_span _ v0 (vecMul_aeval_weightPolynomial_mem T y hTy w u ks b hb hsp S hS _ hv0T hu0 h0)

end

end AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights
