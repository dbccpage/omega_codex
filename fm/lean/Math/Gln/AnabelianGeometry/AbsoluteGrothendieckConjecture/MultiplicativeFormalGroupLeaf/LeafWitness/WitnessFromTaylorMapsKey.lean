import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.WitnessOverCp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionSections.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionSections
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TwoAsm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure levelTaylorData (P : discreteValuedGaloisData p Cp G) (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) where
  tau : (n : ℕ) → 0 ≤ n →
    ((rankOneBase P).A n ⊤ →+* MvPowerSeries (Fin (rankOneBase P).g) (rankOneBase P).Ainf)
  tau_mem : ∀ n (hn : 0 ≤ n) x I, coeff I (tau n hn x) ∈ (rankOneBase P).A n ⊤
  tau_const : ∀ n (hn : 0 ≤ n) x, constantCoeff (tau n hn x) = x
  tau_bound : ∀ n (hn : 0 ≤ n) x I,
    (rankOneBase P).snorm (coeff I (tau n hn x)) ≤ (levelRadius p n)⁻¹ ^ multiIndexTotalDegree I * (rankOneBase P).snorm x
  tau_j : ∀ n (hn : 0 ≤ n) f,
    tau n hn (integralRestrictionSection P hI hO n f) =
      MvPowerSeries.map (((rankOneBase P).A n ⊤).subtype.comp (integralRestrictionSection P hI hO n)) (baseTaylorMap P f)
  tau_i : ∀ m n (hm : 0 ≤ m) (hn : 0 ≤ n) (hmn : m ≤ n) (x : (rankOneBase P).A m ⊤),
    tau n hn ⟨x, (rankOneBase P).A_mono hmn ⊤ x.2⟩ =
      MvPowerSeries.subst
        (fun i => MvPowerSeries.map (algebraMap Cp (rankOneBase P).Ainf)
          ((rankOneBase P).powerSeriesFamilyIterate (multiplicativePSeries (rankOneBase P)) (n - m) i))
        (tau m hm x)

def kummerDataOfSections (P : discreteValuedGaloisData p Cp G) (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (hN : levelRestrictionNormLower P)
    (Tt : levelTaylorData P hI hO) : rankOneKummerData P where
  j := fun n _ => integralRestrictionSection P hI hO n
  j_equiv := fun n _ => integralRestrictionSection_equiv P hI hO n
  j_lin := fun n _ => integralRestrictionSection_lin P hI hO n
  j_norm := fun n _ => integralRestrictionSection_norm P hI hO hN n
  j_ev := fun n _ => integralRestrictionSection_ev P hI hO n
  tau := Tt.tau
  tau_mem := Tt.tau_mem
  tau_const := Tt.tau_const
  tau_bound := Tt.tau_bound
  tau_j := Tt.tau_j
  tau_i := Tt.tau_i

def leafSectionDataOfSections (P : discreteValuedGaloisData p Cp G) (hp3 : 3 ≤ p) (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P)
    (hN : levelRestrictionNormLower P) (Tt : levelTaylorData P hI hO) :
    leafSectionData P (kummerDataOfSections P hI hO hN Tt) where
  jt := restrictionSection P
  levelRestriction_mem₂ := restrictionSection_mem P hO
  jt_add := restrictionSection_add P hI hO
  jt_mul := restrictionSection_mul P hI hO
  jt_C := restrictionSection_C P hI
  levelRestriction_integral := fun n f => restrictionSection_int P hI hO n f
  levelRestriction_unit := restrictionSection_binomialUnit P hI
  levelRestriction_leafCoord := restrictionSection_mulFormalLog P hI
  levelRestriction_mulP := restrictionSection_succ_subst_multiplicativePSeries P hI hO
  levelRestriction_norm := snorm_restrictionSection_le_gaussNorm P hO hN
  jt_act := ainfAction_restrictionSection P hI hO
  levelRestriction_leafDeriv := restrictionSection_mulInvariantDerivation P hI hO
  k_mem := fun n x hx => levelRestriction_mem P hp3 n x hx
  k_norm := fun n x hx => levelRestriction_snorm_le P hp3 n x hx
  k_levelRestriction := levelRestriction_restrictionSection P hO
  k_inj := hI

theorem three_le_of_ne_two (hp2 : p ≠ 2) : 3 ≤ p := by
  have := (Fact.out : p.Prime).two_le
  omega

theorem witness_key (P : discreteValuedGaloisData p Cp G) (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k)
    (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (hN : levelRestrictionNormLower P) (Tt : levelTaylorData P hI hO) :
    W4Norm (rankOneBase P) ∧ (rankOneBase P).taAreMonomialVariables ∧ (rankOneBase P).h = 1 ∧
      ∃ N : leafBundle (rankOneBase P) (rankOneLeafData P (kummerDataOfSections P hI hO hN Tt))
          (multiplicativeLeaf P _ (leafSectionDataOfSections P (three_le_of_ne_two hp2) hI hO hN Tt)), N.B.m = 2 ∧
        ∀ i j : Fin 2, i ≠ j →
          (twoClassAnalyticData P _ (leafSectionDataOfSections P (three_le_of_ne_two hp2) hI hO hN Tt) k hk).x i -
            (twoClassAnalyticData P _ (leafSectionDataOfSections P (three_le_of_ne_two hp2) hI hO hN Tt) k hk).x j ∉
              leafClassLattice (rankOneBase P) := by
  obtain ⟨h1, h2, h3, N, hN', hcl, _⟩ :=
    rankTwoLeafBundle_twoClassAnalyticData_spec P hp2 k hk _ (leafSectionDataOfSections P (three_le_of_ne_two hp2) hI hO hN Tt)
  exact ⟨h1, h2, h3, N, hN', hcl⟩

end

theorem witness_Cp_key {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp2 : p ≠ 2) (k : ℕ)
    (hk : 1 ≤ k) (hI : levelRestrictionInjective (galoisDataOfUnramifiedDiscrete T2)) (hO : levelRestrictionSurjective (galoisDataOfUnramifiedDiscrete T2))
    (hN : levelRestrictionNormLower (galoisDataOfUnramifiedDiscrete T2)) (Tt : levelTaylorData (galoisDataOfUnramifiedDiscrete T2) hI hO) :
    W4Norm (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) ∧ (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).taAreMonomialVariables ∧
      (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).h = 1 ∧
      ∃ N : leafBundle (rankOneBase (galoisDataOfUnramifiedDiscrete T2))
          (rankOneLeafData (galoisDataOfUnramifiedDiscrete T2) (kummerDataOfSections (galoisDataOfUnramifiedDiscrete T2) hI hO hN Tt))
          (multiplicativeLeaf (galoisDataOfUnramifiedDiscrete T2) _
            (leafSectionDataOfSections (galoisDataOfUnramifiedDiscrete T2) (three_le_of_ne_two hp2) hI hO hN Tt)), N.B.m = 2 ∧
        ∀ i j : Fin 2, i ≠ j →
          (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) _
              (leafSectionDataOfSections (galoisDataOfUnramifiedDiscrete T2) (three_le_of_ne_two hp2) hI hO hN Tt) k hk).x i -
            (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) _
              (leafSectionDataOfSections (galoisDataOfUnramifiedDiscrete T2) (three_le_of_ne_two hp2) hI hO hN Tt) k hk).x j ∉
              leafClassLattice (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) :=
  witness_key (galoisDataOfUnramifiedDiscrete T2) hp2 k hk hI hO hN Tt

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
