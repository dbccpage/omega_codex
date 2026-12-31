import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.ConjugationLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.RootsOfUnityStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.LocalGenusZeroData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.FrobeniusQuotientInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.CanonicalGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.AutomorphismsFixingParameter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.TowerTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Conjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.PrimitiveRootResidues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.RootsNormPower
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.ResidueFieldAlgebraic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.Closure

noncomputable section

open Pointwise

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

theorem genusZeroDataMatchAtPlace_of (hI : Fr0InL) (hG : Fr0GalL) (hC : FrobeniusConjPreservesDeckGroup) (hT : TowerTransportAlongConstants) (hJ : PlacesOverPointConjugate)
    (hU : CanonicalGeneratorUniqueOfRoots) (hP : CanonicalGeneratorPowConj) (hCl : ClosureResidueFieldIsAlgClosed)
    (hR : ResiduesCompatibleRoots) (hRQ : NormPowerCompatibleRoots) : GenusZeroDataMatchAtPlace := by
  intro l n hl hn K _ _ E _ _ _ E' _ _ _ π π' c c' ze hsurj hze S hInn u hu huS hl0 b b' hF hF' σ hσ hbb
  obtain ⟨hN, -, al, hM, ⟨Wb, hWb, hcan⟩, g, hgF, e, he, ph, hph1, hph2, hrel⟩ := hF
  obtain ⟨hN', -, al', hM', ⟨Wb', hWb', hcan'⟩, g', hgF', e0, he0, ph', hph1', hph2', hrel'⟩ := hF'
  have hQ : 1 ≤ GenusZeroNumberField.nrm u := GenusZeroMatchConjugation.nrm_pos u g hgF
  have hk : IsAlgClosed (GenusZeroSpecialisation.ClosureResidueField u) := hCl K u
  obtain ⟨Th, θ, hTt, hTc, hθ, hTW⟩ := hT (GenusZeroSpecialisation.ClosureResidueField u) l n b b' σ hk hl hl0 hN hbb
  have hTs_t : Th.symm (tM l b') = tM l b := by rw [← hTt, RingEquiv.symm_apply_apply]
  have hTs_c : ∀ x, Th.symm (cM l b' x) = cM l b (σ.symm x) := by
    intro x
    have := hTc (σ.symm x)
    rw [RingEquiv.apply_symm_apply] at this
    rw [← this, RingEquiv.symm_apply_apply]
  have hp1t : FixesLineCoordinate l b' (Th.symm.trans (ph.trans Th)) := by
    show Th (ph (Th.symm (tM l b'))) = tM l b'
    rw [hTs_t, hph1, hTt]
  have hp1c : ActsAsPowOnConstants l b' (GenusZeroNumberField.nrm u) (Th.symm.trans (ph.trans Th)) := by
    intro x
    show Th (ph (Th.symm (cM l b' x))) = _
    rw [hTs_c, hph2, hTc, map_pow, RingEquiv.apply_symm_apply]
  obtain ⟨d, hd⟩ := hG (GenusZeroSpecialisation.ClosureResidueField u) l n (GenusZeroNumberField.nrm u) b' _ ph' hp1t hph1' hp1c hph2'
  have h1 : ∀ w, ph' (d w) = Th (ph (Th.symm w)) := fun w => (hd w).symm
  have hcn := hC (GenusZeroSpecialisation.ClosureResidueField u) l n (GenusZeroNumberField.nrm u) b hk hQ ph hph1 hph2
  obtain ⟨j, hj⟩ := hsurj (g'⁻¹ * g)
  obtain ⟨f, hfk, hf⟩ := hInn u hu huS j (by rw [hj]; exact hI K u g g' hgF hgF')
  have hkk : ((al' d : π'.ker) : E') ∈ π'.ker := (al' d).2
  obtain ⟨e', he'⟩ : ∃ e' : E', e' = e0 * j * (f⁻¹ * ((al' d : π'.ker) : E')) := ⟨_, rfl⟩
  have hconjE : ∀ X : E', X ∈ π'.ker →
      e' * X * e'⁻¹ = e0 * (((al' d : π'.ker) : E') * X * ((al' d : π'.ker) : E')⁻¹) * e0⁻¹ := by
    intro X hX
    have hm : (f⁻¹ * ((al' d : π'.ker) : E')) * X * (f⁻¹ * ((al' d : π'.ker) : E'))⁻¹ ∈ π'.ker :=
      π'.ker.mul_mem (π'.ker.mul_mem (π'.ker.mul_mem (π'.ker.inv_mem hfk) hkk) hX)
        (π'.ker.inv_mem (π'.ker.mul_mem (π'.ker.inv_mem hfk) hkk))
    have h := hf _ hm
    calc e' * X * e'⁻¹ = e0 * (j * ((f⁻¹ * ((al' d : π'.ker) : E')) * X *
          (f⁻¹ * ((al' d : π'.ker) : E'))⁻¹) * j⁻¹) * e0⁻¹ := by rw [he']; group
      _ = e0 * (f * ((f⁻¹ * ((al' d : π'.ker) : E')) * X *
          (f⁻¹ * ((al' d : π'.ker) : E'))⁻¹) * f⁻¹) * e0⁻¹ := by rw [h]
      _ = _ := by group
  have hz := hR K l ze u hl hze hl0
  have hzQ := hRQ K l u g _ hl hgF hl0 hz
  refine ⟨g, al.symm.trans (θ.trans al'), hgF, e, e', he, ?_, ?_, ?_, ?_⟩
  · rw [he', map_mul, map_mul, map_mul, map_inv, he0, hj, (MonoidHom.mem_ker).mp hfk,
      (MonoidHom.mem_ker).mp hkk]
    group
  · exact GenusZeroMatchConjugation.transport_conj_coe_eq ph ph' Th θ hθ d h1 al al' e e0 e' hrel hrel' hcn hconjE
  · exact GenusZeroMatchConjugation.exists_map_cuspSubgroup_eq_conj c c' al al' θ hM hM'
      (fun i W hW => (hTW i W hW).imp fun W' h => ⟨h.1, h.2.1⟩)
      (fun i W W' h h' => (hJ (GenusZeroSpecialisation.ClosureResidueField u) l n b' (b' i) hk hl hl0 hN' W W' h h').imp fun d h => h.1)
  · intro i hi
    obtain ⟨i, hi'⟩ := i
    simp only at hi
    subst hi
    have hb0' : b' ⟨0, hi'⟩ = some 0 := (hN'.2 ⟨0, hi'⟩).1 rfl
    obtain ⟨W'', hW'', -, hcb⟩ := hTW ⟨0, hi'⟩ Wb hWb
    have hcan2 : ∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (resOr u (ze m)) W'' (θ (al.symm (c ⟨0, hi'⟩))) := by
      intro m
      have := hcb m _ _ (hcan m)
      rwa [hσ] at this
    obtain ⟨dd, -, hddc⟩ := hJ (GenusZeroSpecialisation.ClosureResidueField u) l n b' (b' ⟨0, hi'⟩) hk hl hl0 hN' W'' Wb' hW'' hWb'
    have hun := hU (GenusZeroSpecialisation.ClosureResidueField u) l n b' hk hl hl0 hN' (fun m => resOr u (ze m)) hz ⟨0, hi'⟩ Wb' hWb' _ _
      (fun m => hddc m _ _ (hcan2 m)) hcan'
    obtain ⟨s2, hs2⟩ := hC (GenusZeroSpecialisation.ClosureResidueField u) l n (GenusZeroNumberField.nrm u) b' hk hQ ph' hph1' hph2' (al'.symm (c' ⟨0, hi'⟩))
    have hr : ((al' s2 : π'.ker) : E') = e0 * (c' ⟨0, hi'⟩ : E') * e0⁻¹ := by
      rw [hrel' _ _ hs2, ContinuousMulEquiv.apply_symm_apply]
    obtain ⟨hpow, W2, hW2, hc2⟩ := hP (GenusZeroSpecialisation.ClosureResidueField u) l n (GenusZeroNumberField.nrm u) b' hk hl hl0 hN' hQ ph' hph1' hph2'
      (fun m => resOr u (ze m)) (b' ⟨0, hi'⟩) Wb' hWb' _ s2 hcan' hs2
    have hW2' : GenusZeroSpecialisation.Over l b' (b' ⟨0, hi'⟩) W2 := by
      rw [hb0'] at hW2 ⊢
      simpa [zero_pow (show GenusZeroNumberField.nrm u ≠ 0 by omega)] using hW2
    obtain ⟨dd2, -, hdd2⟩ := hJ (GenusZeroSpecialisation.ClosureResidueField u) l n b' (b' ⟨0, hi'⟩) hk hl hl0 hN' Wb' W2 hWb' hW2'
    have hun2 := hU (GenusZeroSpecialisation.ClosureResidueField u) l n b' hk hl hl0 hN' (fun m => resOr u (ze m) ^ GenusZeroNumberField.nrm u) hzQ ⟨0, hi'⟩ W2
      hW2' _ _ hc2 (fun m => hdd2 m _ _ (hpow m))
    exact ⟨⟨(al' dd)⁻¹, GenusZeroMatchConjugation.marking_apply_eq_conj_of_conj_eq al' _ dd _ hun⟩,
      GenusZeroMatchConjugation.exists_conj_eq_conj_pow π'.normal_ker al' d s2 dd2 _ _ e0 e' hr hun2 hconjE⟩

theorem genusZero_hypothesisTransfer_holds : Fr0HypL :=
  fr0HypL_of (kernelHasGenusZeroType_of residueFieldAlgebraicOverPrime_holds closureResidueFieldIsAlgClosed_holds)
    (genusZeroDataMatchAtPlace_of frobeniusQuotientInertia_holds towerAut_differ_by_deck_element frobeniusConjPreservesDeckGroup_holds TowerTransportProof.towerTransportAlongConstants_holds placesOverPointConjugate_holds canonicalGeneratorUniqueOfRoots_holds
      canonicalGeneratorPowConj_holds closureResidueFieldIsAlgClosed_holds residuesCompatibleRoots_holds normPowerCompatibleRoots_holds)

end G
end PadicSections
