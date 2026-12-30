import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EulerProductHolomorphy
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationDeterminant
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationLFunction
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.GodementJacquet
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.TrivialityCriterion
section
open NumberField
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
theorem artinQ (c5 : TotallyRealAndCMFunctoriality.ArtinAutomorphyTotallyReal) (hL : GodementJacquetLFunction₂) (hO : ContragredientHypotheses) (hD : FrobeniusContragredientCompat) (hN : NonTriv) (hK : OpenKer) (hR : Roots)
    (hH : Hol) (hI : Indep) (k : Fld) [NumberField k] [IsTotallyReal k] : ArtinFor k Qb := by
  intro N ρ hc hi h1 hs
  have : IsGalois k Qb := ⟨⟩
  have fin : Finite ρ.range := (hK k Qb N ρ).2 ((hK k Qb N ρ).1.1 hc)
  obtain ⟨a, b, c⟩ := hO k N ρ hc hi hs
  obtain ⟨π, -, hf, -⟩ := c5 k N (dualI ρ) a b c
  have : ∀ v : Pl k, ∃ Φ : FrobAt Qb v, ∀ s, ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) s =
      Φ.euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := fun v => by
    obtain ⟨V, n, e, p⟩ := hf v
    obtain ⟨Φ, h⟩ := hD k N ρ fin v V n e
    exact ⟨Φ, fun s => by rw [p, ← h]; exact WeilDeligneTheory.P.parFacts.L (ptV k v) N V s⟩
  choose Φ hΦ using this
  obtain ⟨f, x₀, df, hp⟩ := hL k π fun ⟨t, ht⟩ => h1 (hN k N ρ hc Φ t fun v s => (hΦ v s).symm.trans (ht v s))
  choose A hA using fun v => hR k Qb N ρ fin v (Φ v)
  refine ⟨f, df, fun Ψ s h => ?_⟩
  have := hH k N A f x₀ (fun v => ⟨(hA v).1, fun a m => ((hA v).2.1 a m).le⟩) df
    (fun s h => by simpa only [hΦ, (hA _).2.2] using hp s h) s h
  simpa only [← (hA _).2.2, FrobAt.euler_eq, hI k Qb _ _ _ (Φ _) (Ψ _)] using this
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory
theorem frobeniusContragredientCompat₂ : FrobeniusContragredientCompat := by
  intro k _ N ρ hfin v V hN hV
  have hW := WeilDeligneTheory.weil
  have hphi := hW.phi (ptV k v)
  have hle := hW.le (ptV k v)
  have hq : GaloisComparison.qq k (ptV k v).P = Ideal.absNorm v.asIdeal := hphi.2.2.2
  have hm : (Phi k (ptV k v).P)⁻¹ ∈ WW k (ptV k v).P := inv_mem hphi.1
  have h0 : deg k (ptV k v).P 1 = 0 := ((hW.ker (ptV k v) 1 (one_mem _)).1).2 (one_mem _)
  have hmul := hW.mul (ptV k v) _ hphi.1 _ hm
  have hd : deg k (ptV k v).P (Phi k (ptV k v).P)⁻¹ = 1 := by
    have e : deg k (ptV k v).P (Phi k (ptV k v).P * (Phi k (ptV k v).P)⁻¹) = 0 := by
      rw [mul_inv_cancel]; exact h0
    have e' : deg k (ptV k v).P (Phi k (ptV k v).P) = -1 := hphi.2.1
    have hmul' : deg k (ptV k v).P (Phi k (ptV k v).P * (Phi k (ptV k v).P)⁻¹) =
      deg k (ptV k v).P (Phi k (ptV k v).P) + deg k (ptV k v).P (Phi k (ptV k v).P)⁻¹ := hmul
    omega
  have hfrob : IsFrob k (ptV k v).P (Phi k (ptV k v).P)⁻¹ := ((hW.ker (ptV k v) _ hm).2).1 hd
  have hD : Phi k (ptV k v).P ∈ Dec (ptV k v).P ⊓ CharactersWithLocalConditions.Gal k := hle.2 hphi.1
  obtain ⟨hD1, hD2⟩ := Subgroup.mem_inf.1 hD
  let φ' : CharactersWithLocalConditions.Gal k := ⟨Phi k (ptV k v).P, hD2⟩
  have hst : IntermediateField.fixingSubgroupEquiv k (φ'⁻¹ : CharactersWithLocalConditions.Gal k) ∈
      MulAction.stabilizer Gal(Qb/k) (ptV k v).P := by
    rw [MulAction.mem_stabilizer_iff, FiniteGroupAveraging.smI]
    exact inv_mem hD1
  let Φ : FrobAt Qb v :=
    { P := (ptV k v).P
      prime := (ptV k v).max.isPrime
      lies := ⟨(ptV k v).ov.symm⟩
      σ := ⟨_, hst⟩
      frob := fun z => by
        show IntermediateField.fixingSubgroupEquiv k (φ'⁻¹ : CharactersWithLocalConditions.Gal k) • z - _ ∈ _
        rw [FiniteGroupAveraging.sm, ← hq]
        exact hfrob.2 z }
  refine ⟨Φ, fun s => ?_⟩
  have := FiniteGroupAveraging.aux2 ρ hfin v Φ V hN hV hle.1 ⟨_, hphi.1⟩ φ' rfl rfl rfl
    ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  unfold WeilDeligneRep₂.InverseLFactor₂
  rw [hq]
  exact this
end ArtinSatoTate
end
end
section
namespace ArtinSatoTate
theorem artin : Artin := artin_of transp (up (indep profiniteHilbertTheory_holds) (infl profiniteHilbertTheory_holds) sanFrob) fun k _ _ =>
  artinQ LocalLanglandsCorrespondence.Top.theoremC.c5 godementJacquetLFunction (contragredientHypotheses_of_openKer openKer) frobeniusContragredientCompat₂ (nonTriv openKer (indep profiniteHilbertTheory_holds)) openKer roots hol (indep profiniteHilbertTheory_holds) k
theorem dedekind : Dedekind :=
  dedekind_of (noInv artin form openKer) galoisClosureStatement_holds (dedekindZetaEqInducedL_of_permDet permDet (permAr profiniteHilbertTheory_holds) eulerZ) form eulerZ sanFrob
theorem san : FrobeniusExistsAtEveryPlace ∧ TrivialArtinLIsZeta ∧ ArtinLIsDirichletL := ⟨sanFrob, sanOne, sanDir profiniteHilbertTheory_holds⟩
theorem artin_dedekind_both_forms : (ArtinStatement.Artin ∧ ArtinStatement.Dedekind) ∧ ArtinStatementVariant.Artin ∧ ArtinStatementVariant.Dedekind :=
  ⟨⟨artin_first_form_of_artin artin, dedekind_first_form_of_dedekind dedekind eulerZ⟩, artin_second_form_of_artin artin, dedekind_second_form_of_dedekind dedekind eulerZ⟩
end ArtinSatoTate
end
