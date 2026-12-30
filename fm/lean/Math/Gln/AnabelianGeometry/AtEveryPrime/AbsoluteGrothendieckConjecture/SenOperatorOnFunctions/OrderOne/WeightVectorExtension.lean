import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.WeightVectorExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InvarianceStatement


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis AbsoluteGrothendieck.SenOperatorOnFunctions.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tgt_core_atEveryPrime (hEXT : SenOperatorOnFunctionsExistsAtEveryPrime p) (hALG : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hWT : WeightVectorIsEigenvectorAtEveryPrime p) (hsenEquivariant : SenOperatorEquivarianceAtEveryPrime p) (hINV : InvarianceStepAtEveryPrime p)
    (hpolyDiffFiniteDim : PolyDifferenceFiniteDimAtEveryPrime p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hC : CtxAtEveryPrime p ρ) (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T) (V : Subgroup F) (hN : V.Normal)
    (hV : IsOpen (V : Set F)) (k : ℤ) (φ : V → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p ρ V k) (q : F)
    (hq : xt p V q φ ∈ Pol p V 2) : ∀ u ∈ V, ∀ y,
      T (xt p V q φ) (u * y) - (k : ℂ_[p]) * xt p V q φ (u * y) =
        T (xt p V q φ) y - (k : ℂ_[p]) * xt p V q φ y := by
  intro u hu y
  have hp : 2 ≤ p := hC.1.1
  have hA : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hC.1.2.1
  obtain ⟨H1, hH1o, -, hE⟩ := hφ
  obtain ⟨K, hKo, hK0, hK⟩ := tgt_grp p ρ hA hH0 V hV
  have hKeep := tgt_keeps p ρ V K hK
  have hFP1 := (hpolyDiffFiniteDim H0 F ρ hC T hT V hN hV 1).1
  have hFP2 := (hpolyDiffFiniteDim H0 F ρ hC T hT V hN hV 2).1
  have hAF : xt p V 1 φ ∈ Fn p (ac p ρ) := (hFP2 _ (extendByZero_hom_mem_Pol_two p hV φ hE.1)).1
  have hBF : ∀ r : F, xt p V r 1 ∈ Fn p (ac p ρ) := fun r =>
    (hFP1 _ (mem_Pol_one_of_left_invariant p V _ (extendByZero_one_mul_left p V r) (tgt_cont p V hV _ (extendByZero_one_mul_left p V r)))).1
  have hTI : T (xt p V 1 1) = 0 := hINV H0 F ρ hC T hT V hN hV _ (extendByZero_one_mul_left p V 1)
  have hqF : xt p V q φ ∈ Fn p (ac p ρ) := (hFP2 _ hq).1
  let a2 : padicInertiaSubgroup p → F × F → F × F := fun σ z => (ac p ρ σ z.1, ac p ρ σ z.2)
  obtain ⟨T2, hT2⟩ := hEXT hp (F × F) a2
  obtain ⟨⟨A2, hA2e⟩, -, hL2⟩ := hALG hp (F × F) a2 T2 hT2
  have hm : ∀ g, g ∈ A2 ↔ g ∈ Fn p a2 := fun g => by rw [← hA2e]; rfl
  have pb := fun (ι : F × F → F) (h : ∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z, ι (a2 σ z) = ac p ρ σ (ι z)) =>
    hsenEquivariant hp F (F × F) (ac p ρ) a2 T T2 ι ⊤ isOpen_univ h hT hT2
  obtain ⟨a1, -⟩ := pb Prod.fst (fun σ _ z => rfl) _ hAF
  obtain ⟨b1, -⟩ := pb Prod.snd (fun σ _ z => rfl) _ (hBF q)
  obtain ⟨i1, i2⟩ := pb Prod.fst (fun σ _ z => rfl) _ (hBF 1)
  obtain ⟨m1, m2⟩ := pb (fun z => z.1 * z.2) (fun σ _ z => (top_ac_mul p ρ σ _ _).symm) _ hqF
  obtain ⟨s1, s2⟩ := pb Prod.snd (fun σ _ z => rfl) _ hqF
  let Φ : F × F → ℂ_[p] := (xt p V 1 φ ∘ Prod.fst) * (xt p V q 1 ∘ Prod.snd)
  have hΦF : Φ ∈ Fn p a2 := (hm _).1 (A2.mul_mem ((hm _).2 a1) ((hm _).2 b1))
  have hwA := extendByZero_weight p ρ hK0 hKeep k φ hE
  have hwB := tgt_wt_one p ρ V q K hK
  have hΦw : WtA p a2 (K ⊓ H1) k Φ := by
    intro σ hσ z
    show xt p V 1 φ (ac p ρ σ z.1) * xt p V q 1 (ac p ρ σ z.2) =
      cyclotomicCharPow p σ k * (σ • (xt p V 1 φ z.1 * xt p V q 1 z.2))
    rw [hwA σ hσ z.1, hwB σ hσ.1 z.2, chiPow_zero, one_mul, inertia_smul_mul₃]
    ring
  have hTΦ := hWT hp (F × F) a2 T2 hT2 Φ hΦF (K ⊓ H1) k
    (by rw [Subgroup.coe_inf]; exact hKo.inter hH1o) hΦw
  have hΦe : Φ = (xt p V 1 1 ∘ Prod.fst) * ((xt p V q φ ∘ fun z => z.1 * z.2) - xt p V q φ ∘ Prod.snd) := by
    funext z
    show xt p V 1 φ z.1 * xt p V q 1 z.2 = xt p V 1 1 z.1 * (xt p V q φ (z.1 * z.2) - xt p V q φ z.2)
    by_cases hz : z.1 ∈ V
    · have h : xt p V q φ (z.1 * z.2) = φ ⟨z.1, hz⟩ * xt p V q 1 z.2 + xt p V q φ z.2 :=
        extendByZero_hom_apply_mul p V φ hE.1 q ⟨z.1, hz⟩ z.2
      rw [h, extendByZero_one_apply, extendByZero_one_apply, dif_pos hz, dif_pos hz, Pi.one_apply]
      ring
    · rw [extendByZero_one_apply, extendByZero_one_apply, dif_neg hz, dif_neg hz, zero_mul, zero_mul]
  have hS1 : ((xt p V q φ ∘ fun z => z.1 * z.2) - xt p V q φ ∘ Prod.snd) ∈ Fn p a2 :=
    (hm _).1 (A2.sub_mem ((hm _).2 m1) ((hm _).2 s1))
  rw [hΦe, hL2 _ i1 _ hS1, i2, hTI, map_sub, m2, s2] at hTΦ
  have h3 := congrFun hTΦ (u, y)
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply,
    smul_eq_mul, extendByZero_one_apply, dif_pos hu, Pi.one_apply] at h3
  linear_combination h3

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
