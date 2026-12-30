import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.MinimalHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.TaylorMapComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalLogarithm.AdditionFormula

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionSections AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TwoAsm
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem coeff_baseTaylorMap_eq_coeff_hasseMulTaylor (P : discreteValuedGaloisData p Cp G) (f : (rankOneBase P).integralPowerSeries) (I : Fin 1 →₀ ℕ) :
    (coeff I (baseTaylorMap P f)).1 = coeff I (hasseMulTaylor (f.1 : MvPowerSeries (Fin 1) Cp)) := by
  rw [De'_eq_taylor]
  have h := integralMulTaylor_val (rankOneBase P).integralPowerSeries (fun _ => Iff.rfl) f I
  rw [← coeff_map, mulTaylorMap_map] at h
  exact h.trans (congrArg (fun g => coeff I (mulTaylorMap Cp g))
    (map_toO (rankOneBase P).integralPowerSeries (fun _ => Iff.rfl) f))

theorem taylorSectionCompatible_of_scaledLogTaylorFormula (P : discreteValuedGaloisData p Cp G) (hp3 : 3 ≤ p) (hT : scaledLogTaylorFormula p Cp) :
    taylorSectionCompatible P hp3 := by
  intro n f
  ext (I : Fin 1 →₀ ℕ)
  refine Eq.trans ?_ (coeff_map (((rankOneBase P).A n ⊤).subtype.comp
    (integralRestrictionSection P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) n)) I (baseTaylorMap P f)).symm
  have hI := levelRestrictionInjective_thm P hp3
  have hO := levelRestrictionSurjective_thm P hp3
  have hmem1 := levelTaylorRestrict_mem P n
    (integralRestrictionSection P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) n f) I
  have hmem2 := (integralRestrictionSection P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) n
    (coeff I (baseTaylorMap P f))).2
  refine sub_eq_zero.mp (hI n _ (sub_mem hmem1 hmem2) ?_)
  rw [map_sub, sub_eq_zero]
  have hkj : ∀ g : (rankOneBase P).integralPowerSeries,
      levelRestriction P n ((integralRestrictionSection P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) n g :
        (rankOneBase P).A n ⊤) : (rankOneBase P).Ainf) = g.1 := fun g => by
    rw [← restrictionSection_int P hI hO n g]
    exact levelRestriction_restrictionSection P hO n g.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n g)
  have e1 := congrArg (coeff I) (k_tau_of P hT n
    ((integralRestrictionSection P (levelRestrictionInjective_thm P hp3) (levelRestrictionSurjective_thm P hp3) n f : (rankOneBase P).A n ⊤) :
      (rankOneBase P).Ainf))
  rw [coeff_map, hkj] at e1
  exact e1.trans ((coeff_baseTaylorMap_eq_coeff_hasseMulTaylor P f I).symm.trans (hkj _).symm)

theorem witness_final2 {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp3 : 3 ≤ p) (k : ℕ)
    (hk : 1 ≤ k) (hT : scaledLogTaylorFormula p ℂ_[p]) :
    W4Norm (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) ∧ (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).taAreMonomialVariables ∧
      (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).h = 1 ∧
      ∃ N : leafBundle (rankOneBase (galoisDataOfUnramifiedDiscrete T2))
          (rankOneLeafData (galoisDataOfUnramifiedDiscrete T2)
            (kummerDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 hT (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 hT)))
          (multiplicativeLeaf (galoisDataOfUnramifiedDiscrete T2) _
            (leafSectionDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 hT (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 hT))),
        N.B.m = 2 ∧
        ∀ i j : Fin 2, i ≠ j →
          (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) _
              (leafSectionDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 hT (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 hT)) k hk).x i -
            (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) _
              (leafSectionDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 hT (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 hT)) k hk).x j ∉
              leafClassLattice (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) :=
  witness_final T2 hp3 k hk hT (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 hT)

end

theorem scaledLogTaylorFormula_holds (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] :
    scaledLogTaylorFormula p K :=
  fun n g => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Log.scaledLogSubst_taylor_formula p n g

theorem witness_main {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp3 : 3 ≤ p) (k : ℕ)
    (hk : 1 ≤ k) :
    W4Norm (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) ∧ (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).taAreMonomialVariables ∧
      (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).h = 1 ∧
      ∃ N : leafBundle (rankOneBase (galoisDataOfUnramifiedDiscrete T2))
          (rankOneLeafData (galoisDataOfUnramifiedDiscrete T2)
            (kummerDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
              (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p]))))
          (multiplicativeLeaf (galoisDataOfUnramifiedDiscrete T2) _
            (leafSectionDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
              (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])))),
        N.B.m = 2 ∧
        ∀ i j : Fin 2, i ≠ j →
          (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) _
              (leafSectionDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
                (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p]))) k hk).x i -
            (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) _
              (leafSectionDataOfOdd (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
                (taylorSectionCompatible_of_scaledLogTaylorFormula (galoisDataOfUnramifiedDiscrete T2) hp3 (scaledLogTaylorFormula_holds p ℂ_[p]))) k hk).x j ∉
              leafClassLattice (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) :=
  witness_final2 T2 hp3 k hk (scaledLogTaylorFormula_holds p ℂ_[p])

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
