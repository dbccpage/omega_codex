import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TowerLiftsInductions
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.PlacesBelow

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilyOneStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldFamilies GeneralLinearForms.Proofs₂.DegreeOneTransport GeneralLinearForms.Proofs₂.SphericalPlacesBelow

theorem main : NumberFieldPlaces.St_up → RecurrencesAndSeparation.PlacesOverLevelProperties → RecurrencesAndSeparation.St_fs → LiftsInductionsDegreeOne := by
  intro hup hov _ k K _ _ _ _ _ h1 N S S' hS hS'
  have hq := GeneralLinearForms.InducedSystems.numberFieldPlaces_residueCard_holds
  have hO : Over S S' := hov.2.2.1 k K N S S' hS hS'
  have hb : Function.Bijective (algebraMap k K) := Module.Free.bijective_algebraMap_of_finrank_eq_one h1
  have hbO := bijective_algebraMap_ringOfIntegers hb
  refine ⟨fun f a hf => ?_, fun e b he => ?_⟩
  · obtain ⟨g, hg⟩ := (GeneralLinearForms.InducedSystems.s_DegreeOneExtensions_St_iso k K h1 S S' a hO).1 ⟨f, hf⟩
    refine ⟨⟨1, fun _ => g, fun _ => 0⟩, fun w hw => ⟨fun _ => res K a w, fun _ => hg w hw, ?_⟩⟩
    simp [res]
  · let ov : Pl k → Pl K := fun v => ((hup k K).2.1 v).choose
    have hov1 : ∀ v, (ov v).under (𝓞 k) = v := fun v => ((hup k K).2.1 v).choose_spec
    have hov2 : ∀ w : Pl K, ov (w.under (𝓞 k)) = w := fun w => under_inj hbO (hov1 _)
    let a : Sys k := fun v => b (ov v)
    have hres : ∀ w, res K a w = b w := fun w => by
      rw [res_eq hq hup hbO]
      show b (ov _) = _
      rw [hov2]
    have hc : satakeSystemTheory.Cusp S' (res K a) := ⟨e, fun w hw => by rw [hres]; exact he w hw⟩
    obtain ⟨g, hg⟩ := (GeneralLinearForms.InducedSystems.s_DegreeOneExtensions_St_iso k K h1 S S' a hO).2 hc
    refine ⟨⟨1, fun _ => g, fun _ => 0⟩, fun v hv => ⟨fun _ => a v, fun _ => hg v hv, ?_⟩⟩
    have hset : {w : Pl K | w.under (𝓞 k) = v} = {ov v} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => by rw [← h, hov2], fun h => by rw [h, hov1]⟩
    rw [hset, finsum_mem_singleton, f_one hq hup hbO]
    simp only [roots1]
    have hbd : ∀ s : Multiset ℂ, (s.bind fun z => ({z} : Multiset ℂ)) = s := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [ih]
    rw [hbd]
    simp [a]

end GeneralLinearForms.Proofs₂.FieldFamilyOneStep
