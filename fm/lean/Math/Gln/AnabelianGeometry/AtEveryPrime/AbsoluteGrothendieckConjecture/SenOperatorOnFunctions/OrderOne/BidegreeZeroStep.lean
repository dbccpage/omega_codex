import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.BidegreeZeroStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InvarianceStatement


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis AbsoluteGrothendieck.SenOperatorOnFunctions.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tgt_b_atEveryPrime (hpolyDiffFiniteDim : PolyDifferenceFiniteDimAtEveryPrime p) (hALG : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hWT : WeightVectorIsEigenvectorAtEveryPrime p) (hINV : InvarianceStepAtEveryPrime p) (hframeExists : FrameExistsAtEveryPrime p)
    (hQF : BidegreeSpaceBasicPropertiesAtEveryPrime p) (hLEI : DirectionalLeibnizRuleAtEveryPrime p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hC : CtxAtEveryPrime p ρ) (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T) (V : Subgroup F) (hN : V.Normal)
    (hV : IsOpen (V : Set F)) (hB : ∀ f ∈ Pol p V 3, f ∈ IntegerEigenvectorSpan T Set.univ) :
    ∀ g ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1), PP T 2 g = 0 := by
  intro g hg
  have hp : 2 ≤ p := hC.1.1
  obtain ⟨⟨A, hAe⟩, hAT, hL⟩ := hALG hp F (ac p ρ) T hT
  have hQ := hQF H0 F ρ hC V hN hV
  have hD1 : TotalAndWeightOneDegreeBelow 1 1 ⊆ TotalDegreeBelow 1 := by intro d hd; exact hd.1
  have hD2 : TotalAndWeightOneDegreeBelow 1 1 ⊆ TotalDegreeBelow 2 := by
    intro d hd
    have h1 : d.1 + d.2 < 1 := hd.1
    show d.1 + d.2 < 2
    omega
  have polarization_condition : ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1), f ∈ Pol p V 2 := fun f hf =>
    hQ.2.2.2.2.2.2.2.2.1 1 (SS_mono₂ p ρ V hD1 hf)
  have hpol3 : ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1), f ∈ Pol p V 3 := fun f hf =>
    hQ.2.2.2.2.2.2.2.2.1 2 (SS_mono₂ p ρ V hD2 hf)
  have hyp163 := (hpolyDiffFiniteDim H0 F ρ hC T hT V hN hV 1).1
  have hyp164 := (hpolyDiffFiniteDim H0 F ρ hC T hT V hN hV 2).1
  obtain ⟨I, hIdef⟩ : ∃ I, I = xt p V 1 (fun _ : V => (1 : ℂ_[p])) := ⟨_, rfl⟩
  have hIinv : ∀ v ∈ V, ∀ y, I (v * y) = I y := by
    intro v hv y
    rw [hIdef, extendByZero_one_apply, extendByZero_one_apply]
    by_cases hy : y ∈ V
    · rw [dif_pos (V.mul_mem hv hy), dif_pos hy]
    · rw [dif_neg (fun h => hy ((V.mul_mem_cancel_left hv).mp h)), dif_neg hy]
  have hIF : I ∈ Fn p (ac p ρ) := (hyp163 I (mem_Pol_one_of_left_invariant p V I hIinv (tgt_cont p V hV I hIinv))).1
  have hTI : T I = 0 := hINV H0 F ρ hC T hT V hN hV I hIinv
  obtain ⟨H, R, x, w, hHo, hH0, hKeep, hxw, hsp, -, -⟩ := hframeExists H0 F ρ hC V hN hV
  have hTx : ∀ i, PP T 2 (xt p V 1 (x i)) = 0 := by
    intro i
    have hE := (hxw i).2
    have h1 : T (xt p V 1 (x i)) = ((w i : ℤ) : ℂ_[p]) • xt p V 1 (x i) :=
      hWT hp F (ac p ρ) T hT _ (hyp164 _ (extendByZero_hom_mem_Pol_two p hV (x i) hE.1)).1 (H ⊓ H) (w i)
        (by rw [Subgroup.coe_inf]; exact hHo.inter hHo) (extendByZero_weight p ρ hH0 hKeep (w i) (x i) hE)
    rw [fallingFactorial_apply_eigenvector T 2 _ _ h1]
    have hw : w i = 0 ∨ w i = 1 := by have := (hxw i).1; omega
    rcases hw with h | h <;> simp [h, Finset.prod_range_succ]
  let φ : V → ℂ_[p] := fun v => g v
  have hφ : isContinuousHomToCp p V φ :=
    ⟨hg.1.comp continuous_subtype_val, fun u v => by
      simp only [φ, Subgroup.coe_mul]; exact tgt_add p ρ V g hg u u.2 v⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφ)
  have hlin : I * g = ∑ i, a i • xt p V 1 (x i) := by
    funext y
    simp only [hIdef, Pi.mul_apply, extendByZero_one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy : y ∈ V
    · simp only [dif_pos hy, one_mul]
      have h2 := congrFun ha ⟨y, hy⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ] at h2
      exact h2.symm
    · simp [dif_neg hy]
  have hPI : PP T 2 (I * g) = 0 := by
    rw [hlin, map_sum]; simp [map_smul, hTx]
  have hgF : g ∈ Fn p (ac p ρ) := (hyp164 g (polarization_condition g hg)).1
  have hTgF : T g ∈ Fn p (ac p ρ) := hAT g hgF
  have hD : I * PP T 2 g = PP T 2 (I * g) := by
    rw [fallingFactorial_two, fallingFactorial_two, hL I hIF g hgF, hTI, zero_mul, zero_add, hL I hIF (T g) hTgF, hTI, zero_mul,
      zero_add, mul_sub]
  have hV0 : ∀ v ∈ V, PP T 2 g v = 0 := by
    intro v hv
    have h3 := congrFun (hD.trans hPI) v
    simpa [hIdef, extendByZero_one_apply, dif_pos hv] using h3
  obtain ⟨R', w', L, -, hLT, -, -⟩ := hLEI H0 F ρ hC T hT V hN hV 1
  obtain ⟨S, hS⟩ := hQ.2.2.2.2.2.2.2.2.2 (TotalAndWeightOneDegreeBelow 1 1)
  have hSS : PP T 2 g ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1) := by
    have hmem : g ∈ S := by rw [← SetLike.mem_coe, hS]; exact hg
    have h4 := fallingFactorial_mem T S (fun f hf => by
      rw [← SetLike.mem_coe, hS] at hf ⊢; exact (hLT _ hD1 f hf).1) 2 g hmem
    rw [← SetLike.mem_coe, hS] at h4; exact h4
  have hhinv : ∀ v ∈ V, ∀ y, PP T 2 g (v * y) = PP T 2 g y := by
    intro v hv y; rw [tgt_add p ρ V _ hSS v hv y, hV0 v hv, zero_add]
  have hTh : T (PP T 2 g) = 0 := hINV H0 F ρ hC T hT V hN hV _ hhinv
  have hPP : PP T 2 (PP T 2 g) = 0 := by rw [fallingFactorial_two T (PP T 2 g), hTh, map_zero, sub_zero]
  exact fallingFactorial_eq_zero_of_sq_eq_zero T 2 g (hB g (hpol3 g hg)) hPP

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
