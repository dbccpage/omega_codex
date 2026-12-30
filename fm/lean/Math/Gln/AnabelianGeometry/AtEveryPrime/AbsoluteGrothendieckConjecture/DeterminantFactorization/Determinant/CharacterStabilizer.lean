import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.CharacterStabilizer
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators

namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_preservesSubgroupChar_atEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hyp : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x)
    (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p ⊤ ψ) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ PreservesSubgroupChar p ρ H ⊤ ψ := by
  classical
  obtain ⟨hlc, n0, hn0⟩ := hψ
  set U := characterKerInAmbient ⊤ ψ with hU_def
  have hUo : IsOpen (U : Set F) := characterKerInAmbient_open isOpen_univ hlc
  have hNU := characterKerInAmbient_normal ⊤ ψ
  have hUn : U.Normal := ⟨fun u hu v => hNU v (Subgroup.mem_top v) u hu⟩
  have hLOC : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.LocalPropertyAtEveryPrime p := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.loc_main_of_atEveryPrime p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p)
  choose e he he1 _ using hyp.2.2
  obtain ⟨HL, hHLo, hHL0, hL⟩ := hLOC H0 F ρ g n α β x hyp e he he1 U hUn hUo
  refine ⟨HL ⊓ cyclotomicCongruenceSubgroupSucc p n0, by rw [Subgroup.coe_inf]; exact hHLo.inter (cyclotomicCongruenceSubgroupSucc_open p n0),
    fun σ hσ => hHL0 hσ.1,
    fun σ _ u => ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩, fun σ hσ v h => ?_⟩
  have hfix : (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) = ψ v :=
    cyclotomicCongruenceSubgroupSucc_fix p n0 _ hσ.2 _ (by rw [← Units.val_pow_eq_pow_val, hn0 v, Units.val_one])
  rw [hfix]
  have h1 := (hL σ hσ.1).1 (v : F)
  have h2 : ψ ⟨(v : F)⁻¹ * ρ σ (v : F), Subgroup.mem_top _⟩ = 1 := (characterKerInAmbient_mem ⊤ ψ _).1 h1
  have h3 : (⟨ρ σ (v : F), h⟩ : (⊤ : Subgroup F)) =
      v * ⟨(v : F)⁻¹ * ρ σ (v : F), Subgroup.mem_top _⟩ := Subtype.ext (by simp)
  rw [h3, map_mul, h2, mul_one]

end

end AbsoluteGrothendieck.DeterminantFactorization.De
