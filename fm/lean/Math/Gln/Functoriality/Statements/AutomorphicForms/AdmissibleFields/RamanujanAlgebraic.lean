import Gln.Functoriality.Statements.Statements.AdmissibleFields.ExactLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
namespace AdmissibleField
namespace RamanujanAlgebraicForms
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open TotallyRealFunctoriality (ofUnitaryCusp)
section
variable {k : Fld} [NumberField k]
theorem cong_fin {π : UC k} {v : RamanujanSelberg.Pl k} (h : ∀ a ∈ SymmetricPowerDeduction.Loc.sup ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v), a.2 = 0) :
    CyclicBaseChange.Cong 1 (CyclicBaseChange.exF v (ofUnitaryCusp π)) := fun a ha b hb => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  exact ⟨0, by rw [h x hx, h y hy]; simp⟩
theorem cong_inf {π : UC k} {τ : k →+* ℂ} (h : ∀ z ∈ RamanujanSelberg.inf π τ, z.re = 0) : CyclicBaseChange.Cong 1 (CyclicBaseChange.exI τ (ofUnitaryCusp π)) := fun a ha b hb => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  exact ⟨0, by rw [h x hx, h y hy]; simp⟩
end
theorem r3m (H : Prerequisites₂) (hC : In.TemperednessClause) (k : Fld) [NumberField k] (a : SolubleTowers.Adm k) : R3' k ∧ R3u k := by
  have h : TemperedSatakeParameter.H := ⟨H.I, H.Z⟩
  have S := (TotallyRealFunctoriality.smf h.1 h.2).2 k
  refine ⟨fun π hp => TemperedSatakeParameter.temperedCondition_of_tempered h H.jacB π (hC k a π ?_), fun π ⟨v, hv⟩ => TemperedSatakeParameter.temperedCondition_of_tempered h H.jacB π (hC k a π (.inl ⟨v, cong_fin (H.jacU k π v hv)⟩))⟩
  rcases hp with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨τ, hτ⟩
  · refine .inl ⟨v, cong_fin ?_⟩
    have t := (TemperedSatakeParameter.tempered_parameter_iff_of_spherical h π v hv.1).2 hv
    rw [(LocalCoefficients.wlf.laws (ptV k v)).sup_unr ((H.parU k π v).1.1 hv.1)]
    exact t
  · refine .inl ⟨v, cong_fin (((S (TotallyRealFunctoriality.ofUnitaryCusp π) v π.2.2).2.2.1).2 fun c hc => ?_)⟩
    have cu : LocalHarmonicAnalysis.LinkedSegments.Cu (AutomorphicTensorProduct.localComponentClass π.1.2 v) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := ptV k v) ⟨⟨0, π.2.1⟩⟩ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.1.2 v) hv
    have hc' : c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π.1.2 v) := hc
    rw [cu.supp, Multiset.mem_singleton] at hc'
    rw [hc']
    exact AutomorphicTensorProduct.cc_unit π.2.2 v
  · exact .inr ⟨τ, cong_inf hτ⟩
end RamanujanAlgebraicForms
open RamanujanAlgebraicForms
theorem modelA (H : Prerequisites₂) (F : Type) [Field F] [NumberField F] (a : SolubleTowers.Admissible F) :
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (σ : k ≃+* F) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), SolubleTowers.Adm k ∧
      (IsTotallyReal F → IsTotallyReal k) ∧ (∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v) ∧ ∀ f : RamanujanSelberg.Form F, ∃ π : AutomorphicRepresentationsGL.UC k, CyclicBaseChange.FormModel σ pl f π := by
  obtain ⟨k, k', _, _, _, s, σ, -, -, -, hT, hAd, -⟩ := H.model₂ F F
  refine ⟨k, inferInstance, s, AutomorphicRepresentationsGL.plE s, hAd a, hT, fun v => (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport s v)).symm, fun f => ?_⟩
  obtain ⟨y, hn, hs, hi, hj, ht⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := CyclicBaseChange.FormCuspidalModel.rel s y
  refine ⟨x, ⟨r.hn.trans hn, fun v a h => ?_, fun τ l h => (r.hinf τ).trans (hi τ l h), fun P v h => hx P v (hj P v h),
    fun T => ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (RamanujanSelberg.TemperedSatakeParameter.temperedCondition_of_tempered ⟨H.I, H.Z⟩ H.jacB x T))⟩⟩
  obtain ⟨p, e⟩ := hs v a h
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans e⟩
theorem ramanujanAlgebraicAdmissible_of_temperedness (H : Prerequisites₂) (hC : In.TemperednessClause) : In.RamanujanAlgebraicAdmissible := fun K _ _ a => by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, k', _, _, _, s, σ, -, -, -, -, hAd, -⟩ := H.model₂ K K
    obtain ⟨r3, ru⟩ := r3m H hC k (hAd a)
    exact (H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K).2.1
      ((H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s).2.2.1 r3) (RamanujanSelberg.t3u k K s ru)
  · obtain ⟨k, _, σ, pl, ak, -, -, m⟩ := modelA H K a
    rintro f (⟨τ, l, hl, c⟩ | ⟨v, hv⟩)
    · obtain ⟨π, M⟩ := m f
      refine M.tmp (hC k ak π (.inr ⟨τ.comp (σ : k →+* K), fun a ha b hb => ?_⟩))
      have e : CyclicBaseChange.exI (τ.comp (σ : k →+* K)) (TotallyRealFunctoriality.ofUnitaryCusp π) = l.map (·.re) := congrArg _ (M.inf τ l hl)
      rw [e] at ha hb
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
      simpa using c x hx y hy
    · obtain ⟨π, M⟩ := m f
      exact M.tmp (hC k ak π (.inl ⟨pl v, H.jacS k π _ (M.jp _ v hv)⟩))
end AdmissibleField
