import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.ThreeCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.BasisClassPushforward
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.SenTraceWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.MarkingAndFoxMatrix.FoxMatrixPushforward
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.MarkingAndFoxMatrix.MarkingBasisValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.CuspRelations

namespace AbsoluteGrothendieck.LevelTower.AbelConverse
open AbsoluteGrothendieck.PointsSpecialisationsForms AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_determinant_data_of_three_cusps_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (X : CtxAtEveryPrime p) (hNS : NoStableNoncuspidalClass p X.ρ X.x) (M : L0.ModAtEveryPrime X) (z : PtAtEveryPrime M) (hF : M.IsFull)
    (h3 : L1.N3AtEveryPrime X M.V) :
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) (H : Subgroup (padicInertiaSubgroup p)) (N : ℕ)
      (x : Fin N → M.B) (φ : Fin N → ℂ_[p] → ℂ_[p]) (hh : ℤ_[p]),
      Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ CuspClassDecomposition p act U M.T H x φ ∧
      ∀ (i : Fin N) (ν : ℕ) (a : ℤ_[p]),
        ‖(p : ℂ_[p]) ^ ν * φ i (eps p ν ^ (PadicInt.toZModPow ν a).val) + GaussFieldAbelConverse.zc p (hh * a)‖ ≤ ((p : ℝ) ^ ν)⁻¹ := by
  have hBas : FreeProPBasisOfSubgroup p := by apply AbsoluteGrothendieck.PointsSpecialisationsForms.MarkingAndFoxMatrix.freeProPBasisOfSubgroup_holds
  have hFixedPointSumPushforward : FoxMatrixPushesToModuleAtEveryPrime p := foxMatrixPushesToModule_of_eq_pushedFox_atEveryPrime (by apply AbsoluteGrothendieck.PointsSpecialisationsForms.MarkingAndFoxMatrix.moduleMatrixEqPushedFox_holds_atEveryPrime)
  have hVal : DetWeightEqAddCuspWeightsAtEveryPrime p := by apply AbsoluteGrothendieck.PointsSpecialisationsForms.MarkingAndFoxMatrix.detWeightEqAddCuspWeights_holds_atEveryPrime
  have hMm : LinearFormsSeparateSumZeroFamily p := by apply AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas.genusZero_dualVectors_holds
  have hTRW : SenTraceEqDetWeightAtEveryPrime p := senTraceEqDetWeight_holds_atEveryPrime
  obtain ⟨g', n', α', β', y, hMS, hCu, hn'⟩ := h3
  obtain ⟨H1, h1, ρ1, hρ1, hM1, hZ, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp M.V g' _
    α' β' y M.ex.1 hMS hCu
  have hZG := hZ (cuspSupportOfNoStableClass_holds_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp hNS)
  have hInd := ab_indep_atEveryPrime p X M hF g' n' α' β' y hMS hCu
  rcases X with ⟨H0, F, ρ, g, n, α, β, x0, hyp, w01, good⟩
  have hp2 : 2 ≤ p := hyp.1.1
  have hp3 : 2 ≤ p := by
    have hp : p.Prime := Fact.out
    have := hp.two_le
    omega
  obtain ⟨act, c, up, U, hPairStatement, hFox, hBare, hc, -⟩ := (((hC.ex.2.2.2 _).2.2 M).2.2.2.2 z).2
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
  have hm := hMm M.h n' x hsum hInd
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
  obtain ⟨hh, hhb⟩ := ab_h p n' φ hn' hC.ex.1 hDD.2.2.2.1 hInt
  refine ⟨act, c, up, U, H ⊓ H', n', x, φ, hh, hBare, hc, ⟨hn', hsum, hm, hDD.2.2.2.1, hHH'o,
    le_trans inf_le_right hH'G, hχ, w, fun σ => AbsoluteGrothendieck.DeterminantFactorization.push p Y (cA σ), fun σ => AbsoluteGrothendieck.DeterminantFactorization.push p Y (νA σ),
    AbsoluteGrothendieck.DeterminantFactorization.push p Y μA, νc, fun i => ⟨fun I => ((hνc i).1.1 I).mono fun σ hσ => hσ.1,
      fun σ hσ => (hνc i).1.2.1 σ hσ.1, fun σ hσ τ hτ => (hνc i).1.2.2 σ hσ.1 τ hτ.1⟩, hcoc, htr⟩, hhb⟩

end

end AbsoluteGrothendieck.LevelTower.AbelConverse
