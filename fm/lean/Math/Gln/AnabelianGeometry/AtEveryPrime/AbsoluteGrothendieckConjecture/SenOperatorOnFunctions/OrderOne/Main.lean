import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.WeightVectorExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis AbsoluteGrothendieck.SenOperatorOnFunctions.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tgt_of_atEveryPrime (horderTwoFirst : OrderTwoFirstStepAtEveryPrime p) (hINV : InvarianceStepAtEveryPrime p) (hpolyDiffFiniteDim : PolyDifferenceFiniteDimAtEveryPrime p) (hALG : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hWT : WeightVectorIsEigenvectorAtEveryPrime p)
    (hsenEquivariant : SenOperatorEquivarianceAtEveryPrime p) (hEXT : SenOperatorOnFunctionsExistsAtEveryPrime p) (hQF : BidegreeSpaceBasicPropertiesAtEveryPrime p) : DerivativeOnTargetAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc T hT V hN hV q a
  have hC := senOnFunctions_setting_holds_atEveryPrime p H0 F ρ g n α β x hM hW c hc
  have hp : 2 ≤ p := hC.1.1
  obtain ⟨⟨A, hAe⟩, hAT, hL⟩ := hALG hp F (ac p ρ) T hT
  have hm : ∀ f, f ∈ A ↔ f ∈ Fn p (ac p ρ) := fun f => by rw [← hAe]; rfl
  have hQ := hQF H0 F ρ hC V hN hV
  have hFP1 := (hpolyDiffFiniteDim H0 F ρ hC T hT V hN hV 1).1
  have hFP2 := (hpolyDiffFiniteDim H0 F ρ hC T hT V hN hV 2).1
  have hxtP : ∀ h ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow 2), xt p V q h ∈ Pol p V 2 := fun h hh => hQ.2.2.2.2.2.2.2.1 2 h hh q
  have hone : (1 : V → ℂ_[p]) ∈ BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow 2 1) :=
    Submodule.subset_span ⟨(0, 0), by simp [TotalAndWeightOneDegreeBelow], [], [], rfl, rfl, by simp, by simp, by simp⟩
  have h0 : ∀ φ ∈ HomsOfWeight₂ p ρ V 0, xt p V q φ ∈ Fn p (ac p ρ) ∧ T (xt p V q φ) = 0 := by
    intro φ hφ
    have hφ' := hφ
    obtain ⟨H1, -, -, hE⟩ := hφ'
    have hmon : φ ∈ Mon p ρ V (1, 0) := ⟨[φ], [], rfl, rfl, by simpa using hφ, by simp, by simp⟩
    have hQφ : φ ∈ BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow 2 1) := Submodule.subset_span ⟨(1, 0), by simp [TotalAndWeightOneDegreeBelow], hmon⟩
    have hQφ2 : φ ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow 2) := Submodule.subset_span ⟨(1, 0), by simp [TotalDegreeBelow], hmon⟩
    have hP := hxtP φ hQφ2
    have hF := (hFP2 _ hP).1
    have hcore := tgt_core_atEveryPrime p hEXT hALG hWT hsenEquivariant hINV hpolyDiffFiniteDim ρ hC T hT V hN hV 0 φ hφ q hP
    have hinv : ∀ u ∈ V, ∀ y, T (xt p V q φ) (u * y) = T (xt p V q φ) y := by
      intro u hu y; simpa using hcore u hu y
    have hTT : T (T (xt p V q φ)) = 0 := hINV H0 F ρ hC T hT V hN hV _ hinv
    let c0 : F → ℂ_[p] := fun _ => xt p V q φ 1
    have hTc : T c0 = 0 := hINV H0 F ρ hC T hT V hN hV c0 (fun _ _ _ => rfl)
    have hfS : xt p V q φ - c0 ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 2 1) := by
      refine ⟨hP.1.sub continuous_const, by simp [c0], fun y => ?_⟩
      have e : dy p V (xt p V q φ - c0) y =
          (xt p V q 1 y - xt p V q 1 1) • φ + (xt p V q φ y - xt p V q φ 1) • (1 : V → ℂ_[p]) := by
        funext v
        have e1 := extendByZero_hom_apply_mul p V φ hE.1 q v y
        have e2 := extendByZero_hom_apply_mul p V φ hE.1 q v 1
        rw [mul_one] at e2
        simp only [dy, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, c0]
        rw [e1, e2]; ring
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ hQφ) (Submodule.smul_mem _ _ hone)
    have hO := horderTwoFirst H0 F ρ g n α β x hM hW c hc T hT V hN hV _ hfS
    simp only [fallingFactorial_two, map_sub, hTc, hTT, map_zero, sub_zero, zero_sub, neg_eq_zero] at hO
    exact ⟨hF, hO⟩
  have hw1 : ∀ ψ ∈ HomsOfWeight₂ p ρ V 1, xt p V q ψ ∈ Fn p (ac p ρ) ∧ T (T (xt p V q ψ)) = T (xt p V q ψ) := by
    intro ψ hψ
    have hmon : ψ ∈ Mon p ρ V (0, 1) := ⟨[], [ψ], rfl, rfl, by simp, by simpa using hψ, by simp⟩
    have hP := hxtP ψ (Submodule.subset_span ⟨(0, 1), by simp [TotalDegreeBelow], hmon⟩)
    have hcore := tgt_core_atEveryPrime p hEXT hALG hWT hsenEquivariant hINV hpolyDiffFiniteDim ρ hC T hT V hN hV 1 ψ hψ q hP
    have hinv : ∀ u ∈ V, ∀ y, (T (xt p V q ψ) - xt p V q ψ) (u * y) = (T (xt p V q ψ) - xt p V q ψ) y := by
      intro u hu y; simpa using hcore u hu y
    have h1 := hINV H0 F ρ hC T hT V hN hV _ hinv
    rw [map_sub, sub_eq_zero] at h1
    exact ⟨(hFP2 _ hP).1, h1⟩
  have hprod : ∀ l : List (V → ℂ_[p]), (∀ φ ∈ l, φ ∈ HomsOfWeight₂ p ρ V 0) →
      xt p V q l.prod ∈ Fn p (ac p ρ) ∧ T (xt p V q l.prod) = 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil]
      exact ⟨(hFP1 _ (mem_Pol_one_of_left_invariant p V _ (extendByZero_one_mul_left p V q) (tgt_cont p V hV _ (extendByZero_one_mul_left p V q)))).1,
        hINV H0 F ρ hC T hT V hN hV _ (extendByZero_one_mul_left p V q)⟩
    | cons φ l ih =>
      intro hl
      rw [List.prod_cons, extendByZero_mul]
      obtain ⟨hF1, hT1⟩ := h0 φ (hl φ (by simp))
      obtain ⟨hF2, hT2⟩ := ih (fun ψ hψ => hl ψ (by simp [hψ]))
      refine ⟨(hm _).1 (A.mul_mem ((hm _).2 hF1) ((hm _).2 hF2)), ?_⟩
      rw [hL _ hF1 _ hF2, hT1, hT2]
      simp
  refine ⟨fun m hm' => ?_, fun m hm' => ?_⟩
  · obtain ⟨l0, l1, -, h1, hl0, -, rfl⟩ := hm'
    have e : l1 = [] := List.length_eq_zero_iff.mp h1
    subst e
    rw [List.prod_nil, mul_one]
    exact (hprod l0 hl0).2
  · obtain ⟨l0, l1, -, h1, hl0, hl1, rfl⟩ := hm'
    obtain ⟨ψ, rfl⟩ := List.length_eq_one_iff.mp h1
    rw [List.prod_singleton, extendByZero_mul]
    obtain ⟨hUF, hTU⟩ := hprod l0 hl0
    obtain ⟨hΨF, hTTΨ⟩ := hw1 ψ (hl1 ψ (by simp))
    have hTΨF := hAT _ hΨF
    rw [fallingFactorial_two, hL _ hUF _ hΨF, hTU, zero_mul, zero_add, hL _ hUF _ hTΨF, hTU, zero_mul, zero_add, hTTΨ,
      sub_self]

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
