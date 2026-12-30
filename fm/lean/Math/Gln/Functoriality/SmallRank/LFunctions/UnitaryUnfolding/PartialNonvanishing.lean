import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.PureSection
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.FunctionalEquation
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift UnramifiedFixedVectorUnique
open AdelicSymplecticBasics (Pl Fv)
theorem partialLFunctionNonvanishing_holds : PartialLFunctionNonvanishing := by
  intro hB hL hJS E _ _ _ n κ ψ m σ0 ℒ hU hn hG hLf
  intro π p σ 𝒲 z S descentField1 hT hO
  obtain ⟨hQ, hIwa, hWh, hSph1, hFl, hCSL, hSec, hRat, hMatG, h22a, h22b, h22c, h23b, h24, hProjectiveLineFourPlaces, hUnr, hExt, hS0⟩ := hL
  obtain ⟨hPl, hs, hEis, hSmV, hFlathDecomposition, hWhR, hGS, hEG, hEH, hyp149, hConv, hNv, hEnt, hUnf⟩ := hG
  have localCharacter_admissible_of_unramified : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v) := hPl.2.2.2.2.2.2.1
  have hh : IsLocalHeightEquivariant E n := hGS.1
  have hG' : ∀ w, (π.loc w).Good ∧ AutomorphicRepresentationsGL.Generic (π.loc w) (ψ.loc w) := fun w =>
    ⟨((hGS.2.2 π descentField1 false).1 w).1, ((hGS.2.2 π descentField1 false).1 w).2.2⟩
  have hhv : ∀ v (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (k : LocalEvenUnitary n v), k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v →
      UnitaryWhittaker.hv (UnitaryLift.mH a * UnitaryLift.nH b * k) = abA a := fun v a b k hk => by
    rw [(hh v a b k).1, ((hh v 1 0 1).2.2 k hk).2, mul_one]
  obtain ⟨C, hC⟩ := RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ E n π ⟨0, by simp, descentField1⟩
  have hwm : ∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v) := hT.2.2.1.1
  have hb : ∀ v, ∀ j : FamilyBlockIndex (p.F v), ∀ Q ∈ ({(lf (p.F v) (ℒ.at σ v) j).P, (lf (p.F v) (ℒ.at σ v) j).Pd} :
      Set (Polynomial ℂ)), ∀ x, Q.eval x = 0 → qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖ := fun v j Q hQ x hx =>
    ((hLf.basic σ 𝒲 z hT j.1.1 _ j.2 _).2 Q hQ).2.2 x hx
  have key : ∀ du : Bool, ∀ s : ℂ, C + 2 ≤ s.re →
      ∏' v : {v // v ∉ S}, (InverseLocalLFactor (p.F v) (ℒ.at σ v) (p.Z v) du s)⁻¹ ≠ 0 := by
    intro du s hs2
    have pk : ∀ v ∉ S, InverseLocalLFactor (p.F v) (ℒ.at σ v) (p.Z v) du s ≠ 0 ∧
        ‖InverseLocalLFactor (p.F v) (ℒ.at σ v) (p.Z v) du s - 1‖ ≤ 2 ^ (2 * ((2 * n + 1) * n)) * residueCardAbove v ^ (-2 : ℝ) := fun v hv => by
      obtain ⟨fA, χ, D⟩ := exists_sphericalLocalData p (hFl E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v) (p.F v) ⊥)
        (hCSL E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v) (p.F v) ⊥) (hSec E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v) (p.F v) ⊥)
        (hIwa E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v)) (hhv v) hG' (hO v hv).1.1 (localCharacter_admissible_of_unramified v) (hO v hv).2.1 (hO v hv).2.2 du
      obtain ⟨W', hW', t, hs', hcsg, hLu⟩ := (hO v hv).1.2
      exact (unr_pack hn (h23b E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v)) (hSph1 E n v (ψ.at v) hn (localCharacter_admissible_of_unramified v)) (hO v hv).1.1 D
        (hO v hv).2.1 (hwm v) hW' hs' ⟨W', hW', t, hs', hcsg, hLu⟩ (hb v) hC hs2).1
    exact (multipliable_inv_local_factor_and_tprod_ne_zero pk).2
  exact ⟨C + 2, fun s hs => ⟨key false s hs.le, key true s hs.le⟩⟩
end UnitaryWhittaker
