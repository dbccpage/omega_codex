import Gln.Functoriality.TensorProducts.Assembly.SphericalConstituent
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Clauses
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareTempered
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent HasSubquotientSatakeParameter InIndI famC sumParameterFamily)
open SymmetricPowerDeduction.Loc (sup Unr tenP)
namespace SphericalInducingData
variable {k : Fld} [NumberField k] {r : ℕ} {m : Fin r → ℕ}

theorem cuspidalSupport_constituent_eq (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hm : ∀ i, 0 < m i) (σ : ∀ i, Cusp k (Fin (m i))) (v : AutomorphicTensorProduct.Pl k)
    {ρ : Rp (GLv (Fin (∑ i, m i)) v)} (g : ρ.Good) (sq : AutomorphicComparison.IsSubquotientRep (InducedModule.localInducedModule σ hm v) ρ) :
    sup (rec' (ptV k v) _ ρ) = sup (∑ i, (σ i).par (ptV k v)) := by
  have W := LocalCoefficients.wlf
  have P := LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  have gi : ∀ i, ((σ i).loc v).Good := fun i => BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (σ i) v
  have hs := AutomorphicRepresentationsGL.Lc.supp (x := ptV k v) W P (InducedModule.blks hm) (InducedModule.locR σ hm v) 0 ρ (fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (gi i)) g sq
  rw [hs, AutomorphicRepresentationsGL.Lc.sup_sum, AutomorphicRepresentationsGL.Lc.sup_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : rec' (ptV k v) _ ((InducedModule.locR σ hm v i).tw ((0 : Fin r → ℂ) i)) = rec' (ptV k v) _ (InducedModule.locR σ hm v i) :=
    congrArg _ (SphericalConstituent.tw0 (v := (ptV k v).v) _)
  have e2 : rec' (ptV k v) _ (InducedModule.locR σ hm v i) = (σ i).par (ptV k v) := AutomorphicRepresentationsGL.Lc.rec_reidx P _ (gi i)
  exact congrArg sup (e1.trans e2)

theorem satEq (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {n : ℕ} {v : AutomorphicTensorProduct.Pl k} {ρ : Rp (GLv (Fin n) v)} (g : ρ.Good) (s : ρ.Sph) :
    AutomorphicTensorProduct.sat ρ = SymmetricPowerDeduction.Loc.sat (rec' (ptV k v) _ ρ) := by
  have W := LocalCoefficients.wlf
  have P := LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  obtain ⟨α, h⟩ := RankinSelbergTheory.hecke_ex g s
  obtain ⟨α', h', e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, HeckeM ρ α ∧ t = ms α) ⟨_, α, h, rfl⟩
  show Classical.epsilon _ = _
  rw [e]
  exact (Lt.hecke_sat W P (x := ptV k v) g h').2.symm

def isobaricSumOfCuspidal (hm : ∀ i, 0 < m i) (σ : ∀ i, Cusp k (Fin (m i))) : AutomorphicTensorProduct.Isob k := Finset.univ.val.map fun i => AutomorphicTensorProduct.cf (σ i) (hm i)

theorem satake_isobaricSumOfCuspidal (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hm : ∀ i, 0 < m i) (σ : ∀ i, Cusp k (Fin (m i))) (v : AutomorphicTensorProduct.Pl k)
    (h : ∀ i, ((σ i).loc v).Sph) : AutomorphicTensorProduct.satI (isobaricSumOfCuspidal hm σ) v = SymmetricPowerDeduction.Loc.sat (∑ i, (σ i).par (ptV k v)) := by
  rw [AutomorphicRepresentationsGL.sat_sum]
  unfold AutomorphicTensorProduct.satI isobaricSumOfCuspidal
  rw [Multiset.bind_map, Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum]
  exact Finset.sum_congr rfl fun i _ => satEq hG (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (σ i) v) (h i)

theorem parameter_isobaricSumOfCuspidal (hm : ∀ i, 0 < m i) (σ : ∀ i, Cusp k (Fin (m i))) (v : AutomorphicTensorProduct.Pl k) :
    ((isobaricSumOfCuspidal hm σ).map fun p => p.f.par (ptV k v)).sum = ∑ i, (σ i).par (ptV k v) := by
  unfold isobaricSumOfCuspidal
  rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

theorem centralExponent_zero_of_unitary {n : ℕ} {π : Cusp k (Fin n)} (h : π.Unitary) : AutomorphicRepComparison.HasDeterminantExponent π 0 := by
  show (π.twAbs ((-(0 : ℝ) : ℝ) : ℂ)).Unitary
  rw [neg_zero, Complex.ofReal_zero, RankinSelbergTheory.GammaVerticalStrips.tw_zero]
  exact h
end SphericalInducingData

theorem inducingDataSpherical_holds : InducingDataSpherical := by
  intro hG k _ hAd n n' r m π π' σ u V₀ V₁ hn hn' hm hu hu' hs hs' hI hV hOff
  have W := LocalCoefficients.wlf
  have P := LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  have hle : V₁ ≤ InducedModule.globalInducedModule σ := fun f hf => Submodule.subset_span (hV f hf)
  have hsm : ∀ f ∈ V₁, RankinSelbergTheory.Sm f := fun f hf => (hV f hf).1.sm
  have gi : ∀ i v, ((σ i).loc v).Good := fun i v => BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (σ i) v
  obtain ⟨ψ, ⟨r', m', ρ, y, hN, hρ, rfl⟩, hsup, heq, -⟩ := ((AutomorphicRepComparison.twJ (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) WeilDeligneDictionary.gDim k).2.1
    ((AdmissibleField.admissibleFieldClauses_hold hG).c2 k hAd)) n n' π π' 0 0 hn hn' (SphericalInducingData.centralExponent_zero_of_unitary hu) (SphericalInducingData.centralExponent_zero_of_unitary hu')
  have hρ0 : ∀ j, 0 < m' j := fun j => (hρ j).1
  have key : ∀ v, v ≠ u → (∀ i, ((σ i).loc v).Sph) → (∀ j, ((ρ j).loc v).Sph) →
      ∑ i, (σ i).par (ptV k v) = ∑ j, (ρ j).par (ptV k v) := by
    intro v hv s1 s2
    obtain ⟨τ, gτ, lτ, eτ⟩ := hOff.1 v (by simpa using hv)
    obtain ⟨τ', gτ', lτ', sq, -⟩ := InducedModule.locFin k r m hm σ v V₀ V₁ (InducedModule.finSp k r m hm σ v) hI hle
    obtain ⟨f, f0, hf⟩ := AutomorphicRepComparison.LocalComponent.core hI hsm lτ lτ' gτ.2.2
    have iso := AutomorphicRepresentationsGL.Loc.iso_of_irreducible_of_ne_zero gτ'.2 gτ.2 f f0 hf
    have e1 : rec' (ptV k v) _ τ' = rec' (ptV k v) _ τ := AutomorphicRepresentationsGL.Lc.rec_iso P gτ' iso
    have u1 : Unr (∑ i, (σ i).par (ptV k v)) :=
      AutomorphicComparison.unr_sum.2 fun i => (P.cas (ptV k v) (Fin (m i)) ((σ i).loc v) (gi i v)).1 (s1 i)
    have u2 : Unr (∑ j, (ρ j).par (ptV k v)) :=
      AutomorphicComparison.unr_sum.2 fun j => (P.cas (ptV k v) (Fin (m' j)) ((ρ j).loc v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (ρ j) v)).1 (s2 j)
    rw [← AutomorphicRepresentationsGL.Lc.sup_unr u1, ← AutomorphicRepresentationsGL.Lc.sup_unr u2, ← SphericalInducingData.cuspidalSupport_constituent_eq hG hm σ v gτ' sq, e1, eτ]
    exact (hsup v).symm
  have hAB : SphericalInducingData.isobaricSumOfCuspidal hm σ = SphericalInducingData.isobaricSumOfCuspidal hρ0 ρ := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds (AdmissibleField.prerequisites_holds hG).I k _ _ (by
    filter_upwards [Filter.eventually_all.2 fun i => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (σ i), Filter.eventually_all.2 fun j => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (ρ j),
      Filter.eventually_cofinite_ne u] with v h1 h2 h3
    rw [SphericalInducingData.satake_isobaricSumOfCuspidal hG hm σ v h1, SphericalInducingData.satake_isobaricSumOfCuspidal hG hρ0 ρ v h2, key v h3 h1 h2])
  have hu0 : ∑ i, (σ i).par (ptV k u) = ∑ j, (ρ j).par (ptV k u) := by
    rw [← SphericalInducingData.parameter_isobaricSumOfCuspidal hm σ u, ← SphericalInducingData.parameter_isobaricSumOfCuspidal hρ0 ρ u, hAB]
  have p1 : Unr (π.par (ptV k u)) := (P.cas (ptV k u) (Fin n) (π.loc u) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π u)).1 hs
  have p2 : Unr (π'.par (ptV k u)) := (P.cas (ptV k u) (Fin n') (π'.loc u) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' u)).1 hs'
  have hsum : ∑ i, (σ i).par (ptV k u) = (tensorFamily₄ (famC π) (famC π')).fin u :=
    hu0.trans (heq u (AutomorphicRepresentationsGL.Lc.sup_unr p1) (AutomorphicRepresentationsGL.Lc.sup_unr p2))
  refine ⟨fun i => ?_, hsum⟩
  have ut : Unr (∑ i, (σ i).par (ptV k u)) := hsum ▸ (LocalCoefficients.wlf.laws (ptV k u)).unramified_tensorParameter p1 p2
  exact (P.cas (ptV k u) (Fin (m i)) ((σ i).loc u) (gi i u)).2 (AutomorphicComparison.unr_sum.1 ut i)
end FontaineMazurTheory
