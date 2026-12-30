import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Patching
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq)
namespace T3
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem weakBaseChange_sumTwistedBaseChange (I : In) (h : k ≤ k') {Bρ : CF k → Isob k'} {A : Isob k} (hw : ∀ ρ ∈ A, WBC h {U ρ} (Bρ ρ)) : WBC h A (sumTwistedBaseChange Bρ A) := by
  have H : ∀ ρ ∈ A.toFinset, ∀ᶠ w in cofinite, satI (twA (yy ρ) (Bρ ρ)) w = (satI {ρ} (und h w)).map (· ^ fd h w) := fun ρ m => by
    have := isobaricSatake_absTwist_of_isWeakBaseChange I h (U ρ) (yy ρ) (hw ρ (Multiset.mem_toFinset.1 m))
    rwa [absTwist_unitaryPart] at this
  filter_upwards [(Filter.eventually_all_finset _).2 H] with w hw
  rw [sumTwistedBaseChange, isobaricSatake_bind, satI, Multiset.map_bind]
  refine Multiset.bind_congr fun ρ m => ?_
  have := hw ρ (Multiset.mem_toFinset.2 m)
  rwa [isobaric_satake_singleton] at this
theorem realExponent_eq_zero_of_unitary {ρ : CF k} (u : ρ.f.Unitary) : yy ρ = 0 := by
  have := AutomorphicTensorProduct.Pn.exponent_twist_of_unitary 0 ρ u
  rwa [AutomorphicTensorProduct.absTwist_cuspForm_zero] at this
end T3
open T3
theorem baseChange_of_isobaric_sums (I : In) (h : BiquadraticBaseChangeExists) : BCN := by
  intro F _ Q B A hT hS hB
  have H : ∀ ρ : CF F, ∃ X : Isob Q.k, ρ ∈ A → AutomorphicTensorProduct.Unit X ∧ WBC Q.le {U ρ} X ∧ IsExactAtSplitPlaces Q.le {U ρ} X := fun ρ => by
    by_cases m : ρ ∈ A
    · obtain ⟨X, u, w, e⟩ := h F Q B (U ρ) hT hS (unitaryNormalisation_unitary ρ) (fun v hv => AutomorphicTensorProduct.Sl.sph_abs _ (hB v hv ρ m))
      exact ⟨X, fun _ => ⟨u, w, e⟩⟩
    · exact ⟨0, fun h => (m h).elim⟩
  choose Bρ hBρ using H
  have W := weakBaseChange_sumTwistedBaseChange I Q.le (Bρ := Bρ) (A := A) fun ρ m => (hBρ ρ m).2.1
  refine ⟨sumTwistedBaseChange Bρ A, W, fun v w e he => ?_, fun uA π m => ?_, BaseChangeAndInduction.rank_eq_of_weakBaseChange I.glob W⟩
  · exact isobaricSupport_sumTwistedBaseChange (BaseChangeAndInduction.splE_incl he (SupportCharacterSeparation.residueDegree_of_localIso he)).symm fun ρ m => (hBρ ρ m).2.2 v w e he
  · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := exists_of_mem_sumTwistedBaseChange m
    have := (hBρ ρ mρ).1 ξ mξ
    rw [realExponent_eq_zero_of_unitary (uA ρ mρ), AutomorphicTensorProduct.absTwist_cuspForm_zero]; exact this
end TotallyRealFunctoriality
