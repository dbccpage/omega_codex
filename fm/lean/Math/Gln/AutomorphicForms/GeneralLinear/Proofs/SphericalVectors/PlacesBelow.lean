import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.DegreeOneInductions
import Gln.AutomorphicForms.GeneralLinear.InducedSystems.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalPlacesBelow
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SphericalVectors GeneralLinearForms.Proofs₂.DegreeOneTransport

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem under_inj (hb : Function.Bijective (algebraMap (𝓞 F) (𝓞 k))) {w w' : Pl k}
    (h : w.under (𝓞 F) = w'.under (𝓞 F)) : w = w' := by
  apply HeightOneSpectrum.ext
  have h1 : w.asIdeal = (w.under (𝓞 F)).asIdeal.map (algebraMap (𝓞 F) (𝓞 k)) :=
    (Ideal.map_comap_of_surjective (algebraMap (𝓞 F) (𝓞 k)) hb.2 w.asIdeal).symm
  have h2 : w'.asIdeal = (w'.under (𝓞 F)).asIdeal.map (algebraMap (𝓞 F) (𝓞 k)) :=
    (Ideal.map_comap_of_surjective (algebraMap (𝓞 F) (𝓞 k)) hb.2 w'.asIdeal).symm
  rw [h1, h2, h]

theorem roots1 (z : ℂ) : Polynomial.nthRoots 1 z = {z} := by
  unfold Polynomial.nthRoots
  rw [pow_one, Polynomial.roots_X_sub_C]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → NumberFieldPlaces.St_up → St_hI1 := by
  intro hq _ hup F k _ _ _ _ _ h1 e he
  have hb : Function.Bijective (algebraMap F k) := Module.Free.bijective_algebraMap_of_finrank_eq_one h1
  have hbO := bijective_algebraMap_ringOfIntegers hb
  have hfin : {w : Pl k | ¬ ∃ a, Sat w e.φ a}.Finite := he
  obtain ⟨S', hS'⟩ := (hup F k).1 (hfin.toFinset.image fun w => w.under (𝓞 F))
  set S := hfin.toFinset.image fun w : Pl k => w.under (𝓞 F) with hS
  let b : Pl k → Multiset ℂ := fun w => if h : ∃ a, Sat w e.φ a then h.choose else 0
  have hbS : ∀ w ∉ S', Sat w e.φ (b w) := by
    intro w hw
    have hx : ∃ a, Sat w e.φ a := by
      by_contra hc
      exact hw ((hS' w).2 (Finset.mem_image.2 ⟨w, hfin.mem_toFinset.2 hc, rfl⟩))
    simp only [b, dif_pos hx]
    exact hx.choose_spec
  let ov : Pl F → Pl k := fun v => ((hup F k).2.1 v).choose
  have hov : ∀ v, (ov v).under (𝓞 F) = v := fun v => ((hup F k).2.1 v).choose_spec
  have hov2 : ∀ w : Pl k, ov (w.under (𝓞 F)) = w := fun w => under_inj hbO (hov _)
  let a : Sys F := fun v => b (ov v)
  have hres : ∀ w, res k a w = b w := fun w => by
    rw [res_eq hq hup hbO]
    show b (ov _) = _
    rw [hov2]
  have hc : satakeSystemTheory.Cusp S' (res k a) := ⟨e, fun w hw => by rw [hres]; exact hbS w hw⟩
  obtain ⟨g, hg⟩ := (GeneralLinearForms.InducedSystems.s_DegreeOneExtensions_St_iso F k h1 S S' a hS').2 hc
  refine ⟨⟨1, fun _ => g, fun _ => 0⟩, b, ?_, ?_⟩
  · exact (S'.finite_toSet.subset fun w hw => by
      by_contra hc
      exact hw (hbS w hc))
  · refine (S.finite_toSet.subset fun v hv => ?_)
    by_contra hc
    apply hv
    refine ⟨fun _ => a v, fun _ => hg v hc, ?_⟩
    have hset : {w : Pl k | w.under (𝓞 F) = v} = {ov v} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => by rw [← h, hov2], fun h => by rw [h, hov]⟩
    rw [hset, finsum_mem_singleton, f_one hq hup hbO]
    simp only [roots1]
    have hbd : ∀ s : Multiset ℂ, (s.bind fun z => ({z} : Multiset ℂ)) = s := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [ih]
    rw [hbd]
    simp [a]

end GeneralLinearForms.Proofs₂.SphericalPlacesBelow
