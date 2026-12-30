import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.GaloisRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.Projectivity
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.ShimuraVarietyDatum
open UnitaryTraceFormula UnitaryBaseChange AutomorphicRepresentationsGL WeilDeligneTheory UnitarySimilitudeShimura UnitarySimilitudeShimura.HeckePolynomialTransfer in
theorem exists_galoisRep_crystalline_split (h : GaloisRepAtSplitPlaces) : AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)) (s : Pl k), UnitarySimilitudeShimura.Base k E₀ →
    UnitaryLift.Unr k → Odd N → 1 < N → Coh 0 P → SphIn P → cP s ≠ s → AutomorphicRepresentationsGL.SC (P.loc s) →
    ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧
      ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → (P.loc w).Sph → UnitarySimilitudeShimura.CrisBox (N - 1) k v.P r := by
  intro k _ _ p _ ι E₀ N P s hB hU hO h1 hCoh hSph hs hSC
  obtain ⟨un, cs, w0⟩ := hCoh
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have hN : 0 < N := by omega
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists k
  let S : Finset (Pl k) := {s, conjPlace k s}
  have hS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) ∧ conjPlace k w ≠ w ∧ conjPlace k w ∈ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨hSC, hs, by simp [S]⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨by rw [cPl_eq]; exact supercuspidal_conjugatePlace I cs hN hSC, ?_, by simp [S, cPl_cPl]⟩
      rw [cPl_cPl]; exact hs.symm
  obtain ⟨B, _, _, _, _, _, hD, ⟨A⟩⟩ := TameTaylorWilesSystems.exB k N C S hU hO h1 ⟨s, by simp [S]⟩ fun w hw => (hS w hw).2
  have soft := AutomorphicTensorProduct.ubsoft k B N C S A hU hO h1 hD
  obtain ⟨F, hF⟩ := soft.2.1
  have H : DefiniteUnitaryGroup.FrameFacts F := F.facts
  have scS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) := fun w hw => (hS w hw).1
  have nS : ∀ w, (P.loc w).Sph → w ∉ S := fun w hsw hw =>
    SupercuspidalBaseChange.not_sph I.glob h1 (SupercuspidalBaseChange.cuspidal_class_of_supercuspidal (scS w hw)) hsw
  obtain ⟨π', c1, c2, c3, c4⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent k B N C S A hU hO h1 hD (weightZero₃ A) P un cs w0 scS hSph
  have const := const_T H c1
  have mo := AutomorphicTensorProduct.TensorProductFromCohomology.unitary_multiplicity_one_holds k B N C S A hU hO h1 hD _ const (fun w hw => ⟨_, localJacquetLanglandsComponent_map_Tm (c3 w hw)⟩)
    (fun w hw => ⟨_, hF w hw, fixed_map_linearEquiv (c4 w hw _ (hF w hw))⟩)
  obtain ⟨r, r1, r2, r3, r4⟩ := h k E₀ B N C S _ p ι hB hU hO h1 hD const mo.1 mo.2
  refine ⟨r, ⟨r1, r2, fun w v hw hsp' => ?_⟩, fun w v hw hsp' hsph => ?_⟩
  · have hsph : (P.loc w).Sph := by
      by_contra h
      exact hw (Or.inr h)
    have hwp : (p : 𝓞 k) ∉ w.asIdeal := fun h => hw (Or.inl h)
    obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    have := (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).1
      fun h => hwp ((UnitarySimilitudeShimura.Cg.nat_over v p).2 h)
    rw [← e] at this
    have hq : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) := by
      obtain ⟨m, hm⟩ := hO
      have e1 : (N - 1) / 2 = m := by omega
      have e2 : ((N : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
      rw [e1, e2, Complex.cpow_natCast]
    have e' : NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) =
        ((AutomorphicTensorProduct.sat (P.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod := by
      simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
    change HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
    rw [e']
    exact this
  · obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    exact (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).2 ((UnitarySimilitudeShimura.Cg.nat_over v p).1 hw)
end Crystallinity.ShimuraVarietyDatum
namespace Crystallinity
theorem shVarE (h1 : DivisionPlaceOverPrime) (h2 : ShProjE) : ShVarE := ShimuraVarietyDatum.shVarE h1 h2
theorem galoisRepAtSplitPlaces₃ (hs : ShVarE) (hc : UnitarySimilitudeShimura.HasCoh) : GaloisRepAtSplitPlaces := ShimuraVarietyDatum.galoisRepAtSplitPlaces_of_shimura hs hc
theorem crystallineOfSupercuspidalPlace₂ (h : GaloisRepAtSplitPlaces) : CrystallineOfSupercuspidalPlace := fun k _ _ p _ ι E₀ n P s hB hU hE h0 hC hS hs hSC =>
  ShimuraVarietyDatum.exists_galoisRep_crystalline_split h k p ι E₀ (n + 1) P s hB hU hE.add_one (by omega) hC hS hs hSC
end Crystallinity
end
end
section
namespace Crystallinity
theorem shVar : ShVarE := shVarE divisionPlaceOverPrime₂ shProj
theorem ga1 : GaloisRepAtSplitPlaces := galoisRepAtSplitPlaces₃ shVar LocalLanglandsCorrespondence.Top.coh
theorem crystalline_of_supercuspidal_place : CrystallineOfSupercuspidalPlace := crystallineOfSupercuspidalPlace₂ ga1
end Crystallinity
end
