import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.GenusBound.RankAtCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.GenusBound.CharactersAndWeightPolynomial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolatingSeries

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem genusBoundedByWeights_of_rankBound (hKZ : OrderOneMatrixRankBound p) : GenusBoundedByWeights p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g a b hG hSurf hH2 S hWt
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hL⟩ :=
    special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hSurf hG.2.2.2.2.1 hH2
  have hg2 : 2 ≤ g := hSurf.1
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := hG.1
    omega
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hVo : IsOpen (((⊤ : Subgroup F)) : Set F) := isOpen_univ
  have hF := free_of_eq p (⊤ : Subgroup Ph) ((⊤ : Subgroup F).comap pr)
    (Subgroup.comap_top pr).symm (g * 2) (AbsoluteGrothendieck.SenOperatorDepthTwo.surfaceBasisTop gen) hL.2.1
  generalize hgt : (fun j => (⟨(AbsoluteGrothendieck.SenOperatorDepthTwo.surfaceBasisTop gen j : Ph), _⟩ : (⊤ : Subgroup F).comap pr)) = gt
    at hF
  have hgtv : ∀ j, ((gt j : (⊤ : Subgroup F).comap pr) : Ph) = gen (finProdFinEquiv.symm j) := by
    intro j
    rw [← hgt]
    rfl
  obtain ⟨H, hHo, hHH0, hK, -⟩ := hG.2.2.2.2.2 ⊤ hVo
  have hKt : actionPreservesSubgroup p ρt H ((⊤ : Subgroup F).comap pr) := fun σ hσ u => by
    simp only [Subgroup.mem_comap]
    rw [hL.2.2.2.2.2.2.2.1 σ u]
    exact hK σ hσ (pr u)
  have hVto : IsOpen ((((⊤ : Subgroup F).comap pr : Subgroup Ph)) : Set Ph) :=
    hVo.preimage hL.2.2.1
  obtain ⟨aa, U, hMod, hA3a, hA3U⟩ :=
    exists_isSemilinearModuleData_fox_matrices (p := p) H0 Ph ρt hG.2.1 hL.1 hL.2.2.2.2.2.2.1 ((⊤ : Subgroup F).comap pr) H (g * 2) gt
      hVto hHo hHH0 hKt hF
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds p hp3 H aa U hMod
  choose Th hIsMat hnorm hDer using hTh
  have hmain := hKZ (g * 2) 1 (fS S) (max C 0)
    (fun n => senMatrixSeries p (sharpRootEpsilonSubOne p hG.1 n) (Th n)) (by omega) (weightPolynomial_eval_zero_ne_zero S)
    (fun n i k => by
      obtain ⟨h1, h2⟩ := senMatrix_mem_tateAlgebra_gaussNorm_le p hp3 n (Th n) (hIsMat n) i k
      refine ⟨h1, h2.trans ((hnorm n).trans ?_)⟩
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [le_max_left C 0]))
    (fun n ζ hζ => by
      obtain ⟨ψ, hlc, hψn, hψa, hψb⟩ := exists_character_of_generator_values p g _ _ hL.2.2.2.2.1 n
        (fun i => ζ (finProdFinEquiv (i, 0))) (fun i => ζ (finProdFinEquiv (i, 1)))
        (fun i => hζ _) (fun i => hζ _)
      have hz : (fun k => (ψ (comapProjection pr ⊤ (gt k)) : ℂ_[p]) - 1) = fun k => ζ k - 1 := by
        funext k
        congr 1
        have h1 : comapProjection pr ⊤ (gt k) = ⟨pr (gen (finProdFinEquiv.symm k)), Subgroup.mem_top _⟩ :=
          Subtype.ext (congrArg pr (hgtv k))
        rw [h1]
        obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
        rw [Equiv.symm_apply_apply]
        fin_cases j
        · exact hψa i
        · exact hψb i
      have h := rankAtMostOneAtCharacter_holds p H0 F ρ hG Ph g gen pr ρt e ⊤ (g * 2) gt H aa U n (Th n)
        ⟨hL, hVo, hF, hHo, hHH0, hKt, hMod, hA3a, hA3U, hIsMat n, hDer n⟩ S hWt ψ hlc hψn
      rw [hz] at h
      exact h)
  have hd := natDegree_weightPolynomial_le S
  omega

end

end AbsoluteGrothendieck.SenWeightsSurfaceGroups.GenusBoundByWeights
