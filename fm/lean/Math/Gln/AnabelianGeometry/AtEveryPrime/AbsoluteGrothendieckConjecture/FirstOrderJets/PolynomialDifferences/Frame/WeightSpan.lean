import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Frame.WeightSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem weightHom_eq_sum_basis_of_weight_atEveryPrime (hE : SenOperatorOnFunctionsExistsAtEveryPrime p) (hW : WeightVectorIsEigenvectorAtEveryPrime p) (hF : PolyDifferenceFiniteDimAtEveryPrime p) (hC : CtxAtEveryPrime p ρ) (V : Subgroup F)
    (hVn : V.Normal) (hV : IsOpen (V : Set F)) {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]}
    {w : Fin R → ℕ} (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V)
    (hx : ∀ i, isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i))
    (hsp : ∀ φ, isContinuousHomToCp p V φ → KillsInterCuspSubgroup V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x))
    (hli : LinearIndependent ℂ_[p] x) (k : ℤ) (φ : V → ℂ_[p]) (hφ : φ ∈ WeightHomsKillingCusps p ρ V k) :
    ∃ a : Fin R → ℂ_[p], (∀ i, (w i : ℤ) ≠ k → a i = 0) ∧ φ = ∑ i, a i • x i := by
  obtain ⟨⟨H', hH'o, -, hφe⟩, hkl⟩ := hφ
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφe.1 hkl)
  refine ⟨a, fun i hi => ?_, ha.symm⟩
  obtain ⟨T, hT⟩ := hE hC.1.1 F (ac p ρ)
  have hfin := (hF H0 F ρ hC T hT V hVn hV 2).1
  have hTx : ∀ (k' : ℤ) (H'' : Subgroup (padicInertiaSubgroup p)), IsOpen (H'' : Set (padicInertiaSubgroup p)) → ∀ ψ,
      isCyclotomicEigenHom p ρ V H'' k' ψ → T (xt p V 1 ψ) = (k' : ℂ_[p]) • xt p V 1 ψ :=
    fun k' H'' ho ψ hψ => hW hC.1.1 F (ac p ρ) T hT _ (hfin _ (extendByZero_hom_mem_Pol_two p hV ψ hψ.1)).1 (H ⊓ H'') k'
      (by rw [Subgroup.coe_inf]; exact hHo.inter ho) (extendByZero_weight p ρ hH0 hK k' ψ hψ)
  have hlin : xt p V 1 φ = ∑ j, a j • xt p V 1 (x j) := by
    rw [← ha]; funext y
    simp only [extendByZero_one_apply, Finset.sum_apply, Pi.smul_apply]
    split_ifs <;> simp
  have h1 := hTx k H' hH'o φ hφe
  rw [hlin, map_sum] at h1
  simp only [map_smul, hTx _ H hHo _ (hx _)] at h1
  have h2 : ∑ j, (a j * (((w j : ℤ) : ℂ_[p]) - (k : ℂ_[p]))) • x j = 0 := by
    funext v
    have h3 := congrFun h1 (v : F)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extendByZero_one_apply, dif_pos v.2,
      Finset.mul_sum] at h3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc ∑ j, a j * (((w j : ℤ) : ℂ_[p]) - (k : ℂ_[p])) * x j v
        = ∑ j, a j * (((w j : ℤ) : ℂ_[p]) * x j v) - ∑ j, (k : ℂ_[p]) * (a j * x j v) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [sub_eq_zero]; convert h3 using 2
  have hc := Fintype.linearIndependent_iff.mp hli _ h2 i
  rcases mul_eq_zero.mp hc with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) (by exact_mod_cast hi)

end

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
