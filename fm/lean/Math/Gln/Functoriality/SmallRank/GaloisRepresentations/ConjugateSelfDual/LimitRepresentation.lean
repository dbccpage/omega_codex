import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
theorem galoisLimitsAndTwists_holds : GaloisLimitsAndTwists := fun k _ _ p _ ι E₀ N hB =>
  ⟨fun S lam a _ hE hF hm => HeckePolynomialLimits.c1 ι hB S lam a hE hF hm,
   fun S S' lam r r' hS hS' h h' => HeckePolynomialLimits.c2 ι hB hS hS' h h',
   fun S lam r hS h hd => HeckePolynomialLimits.c3 ι hB hS h hd,
   fun S lam x x' t R R' c c' d hS a b e f g hne => HeckePolynomialLimits.c4 ι hB hS a b e f g hne⟩
open UnitarySimilitudeShimura UnitarySimilitudeShimura.HeckePolynomialTransfer in
theorem galoisOddRankSupercuspidal_holds₃ : GaloisOddRankSupercuspidal := by
  intro k _ _ p _ ι E₀ N P s hB hU hO h1 hCoh hSph hs hSC hsp
  obtain ⟨un, cs, w0⟩ := hCoh
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have ga : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary := UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_cohomology LocalLanglandsCorrespondence.Top.coh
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
  obtain ⟨r, r1, r2, r3, r4⟩ := ga k E₀ B N C S _ p ι hB hU hO h1 hD const mo.1 mo.2
  refine ⟨r, r1, r2, fun w v hw hsp' => ?_⟩
  have hsph : (P.loc w).Sph := by
    by_contra h
    exact hw (Or.inr h)
  have hwp : (p : 𝓞 k) ∉ w.asIdeal := fun h => hw (Or.inl h)
  obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
  have far : Far S w := ⟨s, by simp [S], fun p' pp hw' hs' => hwp (by
    have := UnitarySimilitudeShimura.FromSplitPrimes.prime_uniq pp (Fact.out : p.Prime) hs' hsp
    rwa [this] at hw')⟩
  have := (r4 w v ψ _ hsp' far (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).1
    fun h => hwp ((UnitarySimilitudeShimura.Cg.nat_over v p).2 h)
  rw [← e] at this
  have hq : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) := by
    obtain ⟨m, hm⟩ := hO
    have e1 : (N - 1) / 2 = m := by omega
    have e2 : ((N : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
    rw [e1, e2, Complex.cpow_natCast]
  have e' : NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) =
      ((AutomorphicTensorProduct.sat (P.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod := by
    simp only [NormalizedHeckePolynomial, hq]
  change HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
  rw [e']
  exact this
end UnitaryTraceFormula
