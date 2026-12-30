import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.InertPlace
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem nG_one_eq_one : nG (1 : LocalInvolutionMatrixUnits n v) = 1 := unitaryInclusion_injective₃ (by
  rw [← diagonalUnit_one₂, inG_nG_dH_eq_nrmT, map_one, twistedNorm_diagonalUnit]
  rw [show τN (1 : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) = 1 by funext a; simp [τN], diagonalUnit_one₂])
theorem fix_of {G : Type} [Group G] {ρ : Rp G} {J : Subgroup G} {y : ρ.Y} (hy : y ∈ fx ρ J) :
    ∀ j ∈ J, ρ.π j y = y := fun j hj => (Representation.mem_invariants _ _).1 hy ⟨j, hj⟩
theorem finite_doubleCoset_integralLevelSubgroup (hv : ¬ Split v) (s : LocalInvolutionMatrixUnits n v) : (UnitaryTraceComparison.dc (IntegralLevelSubgroup n v) s).Finite := by
  rw [KH_eq_comap_integralGL hv]; exact finite_dc_comap _ s (UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact integralGLSubgroup_open integralGLSubgroup_compact _)
end UnitaryBaseChange.ContractingHeckeOperators
namespace UnitaryBaseChange
open ContractingHeckeOperators
theorem mult : InertHeckeMultiplicativity := by
  intro E _ _ _ n v _ hv _
  refine ⟨mem_unitarySubgroup_iff_mem_range, toGeneralLinear_bijective hv, iwahori_eq_comap_toGeneralLinear hv, KH_eq_comap_integralGL hv, UJ_KH_eq_KG, fun J t t' ht ht' => ?_⟩
  have dh : ∀ s : LocalInvolutionMatrixUnits n v, Kind J s → ∃ τ, s = dH τ := fun s hs => by
    rcases kind_iff.1 hs with ⟨-, rfl⟩ | ⟨τ, rfl, -⟩
    · exact ⟨1, diagonalUnit_one₂.symm⟩
    · exact ⟨τ, rfl⟩
  obtain ⟨τ, rfl⟩ := dh t ht
  obtain ⟨τ', rfl⟩ := dh t' ht'
  refine ⟨kind_mul hv ht ht', kind_st hv ht, unitaryNorm_diagonalUnit_mul τ τ', nG_inv_star_dH τ, fun ρ y hy => ?_, fun σ y hy => ?_⟩
  · rcases kind_iff.1 ht with ⟨hJ, e1⟩ | ⟨σ1, e1, k1⟩
    · subst hJ
      rw [e1, one_mul]
      exact hecke_one_apply_of_fixed₂ ρ.π (fun j hj => hecke_apply_fixed ρ.π (finite_doubleCoset_integralLevelSubgroup hv _) (fix_of hy) hj)
    rcases kind_iff.1 ht' with ⟨hJ, e2⟩ | ⟨σ2, e2, k2⟩
    · subst hJ
      rw [e2, mul_one]
      exact congrArg _ (hecke_one_apply_of_fixed₂ ρ.π (fix_of hy))
    rw [e1, e2]
    exact hkH hv (level_and_mono_of_diagonalKindCondition k1).1 (level_and_mono_of_diagonalKindCondition k1).2 (level_and_mono_of_diagonalKindCondition k2).2 ρ y hy
  · rcases kind_iff.1 ht with ⟨hJ, e1⟩ | ⟨σ1, e1, k1⟩
    · subst hJ
      rw [e1, one_mul, nG_one_eq_one]
      exact hecke_one_apply_of_fixed₂ σ.π (fun j hj => hecke_apply_fixed σ.π (finite_dc_comap _ _ (finite_doubleCoset_integralLevelSubgroup hv _)) (fix_of hy) hj)
    rcases kind_iff.1 ht' with ⟨hJ, e2⟩ | ⟨σ2, e2, k2⟩
    · subst hJ
      rw [e2, mul_one, nG_one_eq_one]
      exact congrArg _ (hecke_one_apply_of_fixed₂ σ.π (fix_of hy))
    rw [e1, e2]
    exact hkG hv (level_and_mono_of_diagonalKindCondition k1).1 (level_and_mono_of_diagonalKindCondition k1).2 (level_and_mono_of_diagonalKindCondition k2).2 σ y hy
end UnitaryBaseChange
