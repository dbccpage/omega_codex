import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.GroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.MarkingStatements

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem determinantData_of_marking_basis_weight_atEveryPrime (hMk : GenusZeroOpenSubgroupMarkingAtEveryPrime p) (hBas : FreeProPBasisOfSubgroup p) (hFixedPointSumPushforward : FoxMatrixPushesToModuleAtEveryPrime p) (hVal : DetWeightEqAddCuspWeightsAtEveryPrime p) (hMm : LinearFormsSeparateSumZeroFamily p)
    (hHh : CommonHomOnPPowerRootsOfUnity p) (hInd : CuspClassesOnlySumRelationAtEveryPrime p) : InCAtEveryPrime p → GaussFieldCocycleHypothesesAtEveryPrime p → GenusZeroWeightNormAtEveryPrime p → SenTraceEqDetWeightAtEveryPrime p → GenusZeroDataExistenceAtEveryPrime p := by
  intro hC hG hHW hTRW X
  rcases X with ⟨H0, F, ρ, g, n, α, β, x0, hyp, w01, good⟩
  intro hg
  dsimp only at hg
  subst hg
  intro hn hNS M z hF
  have hp2 : 2 ≤ p := hyp.1.1
  have hp3 : 2 ≤ p := by
    have hp : p.Prime := Fact.out
    have := hp.two_le
    omega
  obtain ⟨act, c, up, U, hPairStatement, hFox, hBare, hc, -⟩ := (((hC.ex.2.2.2 _).2.2 M).2.2.2.2 z).2
  obtain ⟨g', n', α', β', y, H1, h1, ρ1, hn', hMS, hCu, hρ1, hM1, hZG⟩ := hMk _ rfl hn hNS M.V M.ex.1
  have : CompactSpace M.V := isCompact_iff_compactSpace.mp (M.V.isClosed_of_isOpen M.ex.1).isCompact
  set b' : Fin M.R → (⊤ : Subgroup M.V) := fun r => ⟨M.b r, Subgroup.mem_top _⟩ with hb'def
  have hb' : IsFreeProPBasis p (⊤ : Subgroup M.V) M.R b' := hBas F M.V M.R M.b M.ex.2.1
  obtain ⟨⟨a, UA, yv, hFoxA, hCo⟩, hall⟩ := hG.det H1 M.V ρ1 g' n' α' β' y hM1 hZG M.R b' hb'
  obtain ⟨H, w, cA, φ, hH1, hdet, hDD, hvals⟩ := hall a UA yv hFoxA hCo
  obtain ⟨H', hH'o, hH'1, hH'G, hUpush, hsub, hactY, hcoord⟩ :=
    hFixedPointSumPushforward hC hG _ M act U hF hPairStatement hFox H1 h1 ρ1 hρ1 b' (fun r => rfl) hb' a UA hFoxA
  set Y : Matrix (Fin M.R) (Fin M.h) ℤ_[p] := Matrix.of fun r => M.ab (M.b r : F) with hY
  have hUpush' : ∀ σ ∈ H', U σ = (UA σ).map (AbsoluteGrothendieck.DeterminantFactorization.push p Y) := hUpush
  have hsub' : ∀ σ ∈ H', ∀ f : padicIntMvPowerSeries p M.R, openActionSubst p act σ (AbsoluteGrothendieck.DeterminantFactorization.push p Y f) =
      AbsoluteGrothendieck.DeterminantFactorization.push p Y (AbsoluteGrothendieck.DeterminantFactorization.push p (a σ) f) := hsub
  set x : Fin n' → M.B := fun e => M.ab (y e : F) with hxdef
  have hx : ∀ e, x e = yv e ᵥ* Y := hcoord n' y yv hCo
  have hMC : AbsoluteGrothendieck.DeterminantFactorization.IsOneUnitMulCocycle p H a cA := hDD.2.2.1
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := hDD.1.1
  have hHH'o : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter hH'o
  have hsum : ∑ i, x i = 0 := by
    have h1 : ∑ i, x i = (∑ i, yv i) ᵥ* Y := by
      rw [show (∑ i, yv i) ᵥ* Y = Matrix.vecMulLinear Y (∑ i, yv i) from rfl, map_sum]
      exact Finset.sum_congr rfl fun i _ => hx i
    rw [h1, hDD.2.1.1.1, Matrix.zero_vecMul]
  have hm := hMm M.h n' x hsum (fun s hs => hInd hC hG _ rfl hn hNS M hF g' n' α' β' y hMS hCu s hs)
  have hχ : ∀ σ ∈ H ⊓ H', ∀ i, act σ (toV p (x i)) = toV p (inertiaCyclotomicCharVal p σ • x i) := by
    intro σ hσ i
    rw [hx i, hactY σ hσ.2 (yv i), hDD.2.1.2 σ hσ.1 i, Matrix.smul_vecMul]
  classical
  let νA : padicInertiaSubgroup p → padicIntMvPowerSeries p M.R := fun σ =>
    if h : MvPowerSeries.constantCoeff (cA σ) = 1 then Classical.choose ((hG.ll hp2 M.R).1 _ h) else 0
  have hνA : ∀ σ ∈ H, AbsoluteGrothendieck.DeterminantFactorization.IsIntegralLogarithm p (cA σ) (νA σ) := by
    intro σ hσ
    have h := hMC.2.1 σ hσ
    simp only [νA, dif_pos h]
    exact (Classical.choose_spec ((hG.ll hp2 M.R).1 _ h)).1
  have hWc := hG.wc hp2 M.R H a cA νA hDD.1 hMC hνA
  have hHasW : AbsoluteGrothendieck.DeterminantFactorization.HasCocycleWeights p νA (AbsoluteGrothendieck.DeterminantFactorization.cuspWeightSum p yv φ) := (hWc.2.2 _).1 hDD.2.2.2.2.1
  obtain ⟨μA, νc, -, hνc, hνeq⟩ := hG.supp hp2 M.R n' H a yv νA φ hn' hDD.1 hDD.2.1 hWc.1 hDD.2.2.2.1 hHasW
  obtain ⟨Rh, hRh⟩ := (hG.pu.2 M.R M.h Y).1
  have hR' : ∀ f, AbsoluteGrothendieck.DeterminantFactorization.push p Y f = Rh f := fun f => (hRh f).symm
  have hrow : ∀ e, (Matrix.of ![yv e] : Matrix (Fin 1) (Fin M.R) ℤ_[p]) * Y = Matrix.of ![x e] := by
    intro e
    ext i j
    fin_cases i
    simp [Matrix.mul_apply, hx e, Matrix.vecMul, dotProduct]
  have hcoc : ∀ σ ∈ H ⊓ H', (U σ).det = MvPowerSeries.C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) *
        AbsoluteGrothendieck.DeterminantFactorization.push p Y (cA σ) ∧
      MvPowerSeries.constantCoeff (AbsoluteGrothendieck.DeterminantFactorization.push p Y (cA σ)) = 1 ∧
      AbsoluteGrothendieck.DeterminantFactorization.IsIntegralLogarithm p (AbsoluteGrothendieck.DeterminantFactorization.push p Y (cA σ)) (AbsoluteGrothendieck.DeterminantFactorization.push p Y (νA σ)) ∧
      AbsoluteGrothendieck.DeterminantFactorization.push p Y (νA σ) = ∑ i, AbsoluteGrothendieck.DeterminantFactorization.push p ![x i] (νc i σ) +
        (openActionSubst p act σ (AbsoluteGrothendieck.DeterminantFactorization.push p Y μA) - AbsoluteGrothendieck.DeterminantFactorization.push p Y μA) := by
    intro σ hσ
    have hc1 := hMC.2.1 σ hσ.1
    refine ⟨?_, ((hG.pu.2 M.R M.h Y).2.2.2 (cA σ)).1.trans hc1,
      (hG.ll hp2 M.h).2.2.2.2.1 M.R Y (cA σ) (νA σ) hc1 (hνA σ hσ.1), ?_⟩
    · rw [hUpush' σ hσ.2]
      have hmap : (UA σ).map (AbsoluteGrothendieck.DeterminantFactorization.push p Y) = Rh.mapMatrix (UA σ) := by
        ext i j
        simp [hR']
      rw [hmap, ← AlgHom.map_det, hdet σ hσ.1, map_mul, hR']
      congr 1
      have := Rh.commutes ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p])
      simpa [MvPowerSeries.algebraMap_apply] using this
    · rw [hsub' σ hσ.2, hνeq σ hσ.1]
      simp only [hR']
      rw [map_add, map_sum, map_sub]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← hR']
      exact ((hG.pu.2 M.R M.h Y).2.2.1 1 (Matrix.of ![yv e]) (νc e σ)).trans
        (congrArg (fun yy => AbsoluteGrothendieck.DeterminantFactorization.push p yy (νc e σ)) (hrow e))
  have htr : ∀ ξ : Fin M.h → ℂ_[p], AbsoluteGrothendieck.DeterminantFactorization.Tor p ξ →
      MvPowerSeries.constantCoeff (shift p ξ M.T.trace) = w + ∑ i, φ i (AbsoluteGrothendieck.DeterminantFactorization.ev p ξ (AbsoluteGrothendieck.DeterminantFactorization.grp p (x i))) := by
    intro ξ hξ
    obtain ⟨k, H2, l, hk, hH2, hl, hkl⟩ := hTRW hp3 M.d M.e M.R act c up U M.T hBare ξ hξ
    have hv := hVal hG hp2 M.R M.h n' U UA Y (H ⊓ H') w cA yv φ hHH'o (fun σ hσ => hUpush' σ hσ.2)
      (fun σ hσ => hdet σ hσ.1) (fun σ hσ => hMC.2.1 σ hσ.1) hDD.2.2.2.2.1 ξ hξ k H2 l hH2 hl hkl
    rw [hk, hv]
    simp only [hx]
  have hInt := hG.int M.R n' yv φ hn' hDD.2.1.1 hDD.2.2.2.1 hDD.2.2.2.2.2
  have hnorm : ∀ (e : Fin n') (ν : ℕ) (ζ : ℂ_[p]), 0 < ν → IsPrimitiveRoot ζ (p ^ ν) → ‖φ e ζ‖ = (p : ℝ) ^ ν :=
    fun e ν ζ hν hζ => hHW H0 F ρ n α β x0 hyp hNS M.V g' n' α' β' y M.ex.1 hMS hCu H1 h1 ρ1 hM1.1.2.1 hρ1 w φ
      hDD.2.2.2.1 hvals e ν ζ hν hζ
  obtain ⟨hh, hhne, hhb⟩ := hHh n' φ hn' hC.ex.1 hDD.2.2.2.1 hInt hnorm
  refine ⟨act, c, up, U, H ⊓ H', n', x, φ, hh, hBare, hc, ⟨hn', hsum, hm, hDD.2.2.2.1, hHH'o,
    le_trans inf_le_right hH'G, hχ, w, fun σ => AbsoluteGrothendieck.DeterminantFactorization.push p Y (cA σ), fun σ => AbsoluteGrothendieck.DeterminantFactorization.push p Y (νA σ),
    AbsoluteGrothendieck.DeterminantFactorization.push p Y μA, νc, fun i => ⟨fun I => ((hνc i).1.1 I).mono fun σ hσ => hσ.1,
      fun σ hσ => (hνc i).1.2.1 σ hσ.1, fun σ hσ τ hτ => (hνc i).1.2.2 σ hσ.1 τ hτ.1⟩, hcoc, htr⟩, hhne, hhb⟩

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
