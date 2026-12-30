import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.PrimitiveElements.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Derivation.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs


namespace AbsoluteGrothendieck.SenOperatorTraceBound.Pr
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound

noncomputable section
open AbsoluteGrothendieck.TruncatedMagnusSeries.Top AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule
variable {p : ℕ} [Fact p.Prime]

theorem existsPrimitiveLevel_holds₂_atEveryPrime (p : ℕ) [Fact p.Prime] : PrimitivityStatementAtEveryPrime p := by
  classical
  intro hP H F _ _ _ _ _ _ ρ R b μ hB hμ Θ hΘ y hy
  have hd := (hP.2 F R b μ hB.2.2.1 hB.2.2.2.1 hμ).1
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  have hb := cuspSections_basicProperties_holds p H F ρ R b μ hμ
  have hcol : ∀ n Θ', Der p ρ μ n (fun _ => 1) (fun _ => 1) Θ' → ∀ w, Θ' w emptyWord = 0 := by
    intro n Θ' h w
    have := hb.2.2.1 n _ _ _ h 1 (top_near_all p hB.2.1 fun σ => by simp)
    rw [magnusTruncation_one p hμ] at this
    have e := congrFun this w
    rw [app_eq, Finset.sum_eq_single emptyWord] at e
    · simpa [truncOne] using e
    · intro s _ hs
      rw [truncOne, if_neg fun e => hs (Subtype.ext e), mul_zero]
    · simp
  obtain ⟨Θ1, d1⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex_atEveryPrime p H F ρ R b μ hB hμ 1 _ _ h1 h1
  obtain ⟨Θ2, d2⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex_atEveryPrime p H F ρ R b μ hB hμ 2 _ _ h1 h1
  have c1 := hcol 1 Θ1 d1
  have c2 := hcol 2 Θ2 d2
  have hnil := hb.2.1 4 _ _ _ hΘ y
  obtain ⟨H1, B1, o1, l1, a1, r1, D1⟩ := d1
  obtain ⟨H2, B2, o2, l2, a2, r2, D2⟩ := d2
  obtain ⟨H4, B4, o4, l4, a4, -, D4⟩ := hΘ
  simp only [inv_one, one_mul, mul_one] at a1 a2 a4
  obtain ⟨Θ', D'⟩ := continuousRep_has_derivative_atEveryPrime p (W0 R 1 × W0 R 2) (H1 ⊓ H2) _ hB.1 (o1.inter o2) (isContinuousPadicRep_padicKroneckerProduct r1 r2)
  have hΘ' := senDerivMatrix_padicKroneckerProduct_apply (o1.inter o2) D1 D2 D'
  have hN := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (W0 R 4) (W0 R 1 × W0 R 2) (H4 ⊓ (H1 ⊓ H2)) H4 (H1 ⊓ H2) _ _ Θ Θ'
    (coordinateProductMatrix p) (o4.inter (o1.inter o2)) inf_le_left inf_le_right (fun σ hσ j i => by
      have h3 := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_mat_Z p hμ 4 (fun j i => ∑ i', coordinateProductMatrix p j i' * B4 σ i' i)
        (fun j i => ∑ j', padicKroneckerProduct (B1 σ) (B2 σ) j j' * coordinateProductMatrix p j' i) (fun v j => by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (W0 R 4)))
            (t := (Finset.univ : Finset (W0 R 1 × W0 R 2)))]
          simp only [mul_assoc, ← Finset.mul_sum, M_mu hμ hd,
            ← a4 ⟨σ, l4 hσ.1⟩ hσ.1 v]
          rw [a1 ⟨σ, l4 hσ.1⟩ hσ.2.1 v, a2 ⟨σ, l4 hσ.1⟩ hσ.2.2 v, Finset.sum_mul_sum,
            Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [padicKroneckerProduct]; ring)
      have h4 := congrArg (padicIntToComplexPadic p) (congrFun (congrFun h3 j) i)
      simpa only [padicIntToComplexPadic, repMatrixComplexPadic, map_sum, map_mul] using h4) D4 D'
  have hz : ∀ q : W0 R 1 × W0 R 2, q.1 ≠ emptyWord → q.2 ≠ emptyWord → coordinateProductCombination (wordExtendByZero₂ y) q.1.1 q.2.1 = 0 := by
    rintro ⟨⟨_ | ⟨a, _ | ⟨a', t⟩⟩, h⟩, ⟨u, hu⟩⟩ n1 n2
    · exact absurd rfl n1
    · rcases u with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
      · exact absurd rfl n2
      · simpa [coordinateProductCombination, wordExtendByZero₂] using hy.2.1 a b
      · simpa [coordinateProductCombination, wordExtendByZero₂] using hy.2.2 a b c
      · simp at hu
    · simp at h
  have key : ∀ q : W0 R 1 × W0 R 2, q.1 ≠ emptyWord → q.2 ≠ emptyWord →
      coordinateProductCombination (wordExtendByZero₂ (tt p Θ y)) q.1.1 q.2.1 = 0 := by
    intro q n1 n2
    rw [← sum_coordinateProductMatrix_mul (rankOneBaseCp p).ι]
    simp only [St.st_tt, app_eq, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    simp only [hN, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q' _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_coordinateProductMatrix_mul (rankOneBaseCp p).ι, hΘ']
    by_cases e1 : q'.1 = emptyWord
    · rw [e1, c1, if_neg n1]; simp
    by_cases e2 : q'.2 = emptyWord
    · rw [e2, c2, if_neg n2]; simp
    rw [hz q' e1 e2, mul_zero]
  refine ⟨by rw [St.st_tt]; exact hnil, fun a b => ?_, fun a b c => ?_⟩
  · simpa [coordinateProductCombination, wordExtendByZero₂] using key (⟨[a], by simp⟩, ⟨[b], by simp⟩) (by simp) (by simp)
  · simpa [coordinateProductCombination, wordExtendByZero₂] using key (⟨[a], by simp⟩, ⟨[b, c], by simp⟩) (by simp) (by simp)

end

end AbsoluteGrothendieck.SenOperatorTraceBound.Pr
