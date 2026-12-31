import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetCoordinates.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.ModuleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.JetCoordinates.Naturality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SenMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (shift)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan Thc)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coordinatesExist_holds_atEveryPrime : MatrixCoordinatesExistAtEveryPrime p := by
  classical
  intro hp2 d e R act c up U T hB0 t u hl n ζ hn k
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1 := ⟨n, hn⟩
  obtain ⟨act', N, hle, -, heq, hE, -, hS, -⟩ := AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator.senMatrixOnSmallerGroup_holds_atEveryPrime p hp3 d e R act c up U T hB0 ⊤ (by simp)
  have hz : ∀ i, (1 + (ζ i - 1)) ^ p ^ n = 1 := fun i => by rw [add_sub_cancel, hn]
  obtain ⟨m, hzm⟩ := tor_rad hz
  obtain ⟨K, hK, hKG, hlev⟩ := AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.exists_open_subgroup_congruenceLevel hS.1 (n + 1)
  obtain ⟨m', π, hπ⟩ := AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂.lat_main p (d + 1 + e) n (k + 1)
  obtain ⟨B, hBr, hB⟩ := exists_isContinuousPadicRep_coordinates act' U hS.1.2.1 (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.continuous_lattice_action hS.1) hS.2.1 π hπ K hKG
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p _ K B hp2 hK hBr
  obtain ⟨s, hs, hf, hsp⟩ := jet_factors_through_coordinates_and_surjective (R := R) hz hzm k π hπ
  have hmat : ∀ σ ∈ K, openActionMatrixEntry p act' σ = openActionMatrixEntry p act σ := fun σ hσ => by
    funext i j
    unfold openActionMatrixEntry
    rw [heq σ (hKG hσ)]
  have hJ : ∀ v, jetLinearMap R hzm k v = torsionJet R ζ k fun r => shift p ζ (v.1 r) := fun v => (torsionJet_shift hζ k v.1).symm
  set J := Fintype.linearCombination ℂ_[p] fun q => translatedVector₂ hζ (s q) with hJdef
  have hJa : ∀ y, J y = ∑ q, y q • translatedVector₂ hζ (s q) := fun y => Fintype.linearCombination_apply _ _ y
  have hv : ∀ (y : Fin R × Fin m' → ℂ_[p]) r, (∑ q, y q • integralVectorAtRadius m (s q)).1 r = ∑ q, C (y q) * zA p (s q r) :=
    fun y r => by simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_C_mul, integralVectorAtRadius]
  have hH : ∀ (y : Fin R × Fin m' → ℂ_[p]) r, (∑ q, y q • integralVectorAtRadius m (s q)).1 r ∈ openDiscConvergentSubring p (d + 1 + e) := fun y r => by
    rw [hv]
    exact sum_mem fun q _ => mul_mem (C_mem_openDiscConvergentSubring _) (zA_mem_H _)
  have hsh : ∀ y : Fin R × Fin m' → ℂ_[p], (fun r => shift p ζ ((∑ q, y q • integralVectorAtRadius m (s q)).1 r)) = J y :=
    fun y => funext fun r => by
      rw [hv, hJa, shift_sum_of_mem_openDisc hζ _ fun q => mul_mem (C_mem_openDiscConvergentSubring _) (zA_mem_H _), Finset.sum_apply]
      exact Finset.sum_congr rfl fun q _ => by
        rw [shift_mul_of_mem_openDisc hζ (C_mem_openDiscConvergentSubring _) (zA_mem_H _), torsionShift_C₃, Pi.smul_apply, smul_eq_C_mul]; rfl
  have hJJ : ∀ y, torsionJet R ζ k (J y) = ∑ q, y q • jetLinearMap R hzm k (integralVectorAtRadius m (s q)) := fun y => by
    rw [← hsh, ← hJ, map_sum]
    simp only [map_smul]
  have hZ : ∀ a b : Fin R → padicComplexPowerSeries p (d + 1 + e), torsionJet R ζ k a = torsionJet R ζ k b → VanishesToOrderModuloSpan p ∅ ζ k (a - b) :=
    fun a b hab => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun r I hI => by
      have h0 : torsionJet R ζ k (a - b) = 0 := by rw [map_sub, hab, sub_self]
      simpa using (torsionJet_eq_zero_iff hζ k).1 h0 r I (Nat.lt_succ_iff.2 hI)⟩
  have hd : (p : ℤ_[p]) ^ n ∣ (p : ℤ_[p]) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  refine ⟨m', π, K, B, Θ, J, hπ, hK, hKG.trans hle, fun σ hσ => ⟨hd.trans (hlev σ hσ).1, fun i j => ?_⟩, hBr,
    fun σ hσ x => ?_, hΘ, fun x => hZ _ _ ?_, fun v => ?_, fun x => hZ _ _ ?_⟩
  · rw [← hmat σ hσ]
    exact hd.trans ((hlev σ hσ).2 i j)
  · rw [← hB]
    simp only [auxiliaryActionDatum, openActionSubst, hmat σ hσ]
  · rw [hJJ, ← hf, hJ]
    exact congrArg _ (funext fun r => congrArg (shift p ζ) (iA_eq_zA (x r)))
  · obtain ⟨y, hy⟩ := hsp (torsionJet R ζ k v)
    exact ⟨y, hZ _ _ (by rw [hJJ, hy])⟩
  · have h1 := jetMap_derivative_eq_jetMap_senOperator_atEveryPrime hS hz hzm k π s hs hf hK hlev hB hΘ x
    rw [hJ, hJ, hsh] at h1
    rw [h1]
    congr 1
    have h2 := shift_senOperator_eq_senOperator_map_shift hζ N (T := T) (fun r l s' hs' => hS.2.2.1 s' hs' r l) (hH x)
    rw [hsh] at h2
    refine h2.trans ?_
    funext r
    simp only [SenOperatorOnVectors, Thc, hE t u hl, zero_smul, add_zero, Pi.add_apply, Pi.zero_apply]

end

end AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
