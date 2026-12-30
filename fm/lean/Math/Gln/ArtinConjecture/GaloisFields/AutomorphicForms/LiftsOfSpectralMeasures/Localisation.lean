import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.TwistedLocalParameters
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem local_at (tr : Tree) (np : ArtinGalois.BaseChangeIntermediate.NearPar) (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) {Sg Sg₂ : Finset (RamanujanSelberg.Pl k)} (hsub : Sg ⊆ Sg₂)
    {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k} {x : Dat k} (hx : IsDatumOfIsobaricSum Sg r S x) {m : ℕ} (π : Fin m → Form k) {t : Fin m → ℝ}
    (ht : t ∈ AdmissibleShiftSet Sg₂ π (zeroCoordsAtPlaces Sg₂ x)) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) :
    (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j := by
  obtain ⟨⟨hU, hSph⟩, hr, h0, hs⟩ := hx
  have hA : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum (Sof fo π t)) := by
    filter_upwards [eventually_datum_eq_of_mem_admissibleShiftSet fo Sg₂ π (zeroCoordsAtPlaces Sg₂ x) ht, Sg₂.eventually_cofinite_notMem,
      eventually_all.2 hSph] with u h1 hu hsph j hj
    rw [h1 j hj]
    have hus : u ∉ Sg := fun h' => hu (hsub h')
    obtain ⟨a, ha, hxa⟩ := hs u hus
    have hz : zeroCoordsAtPlaces Sg₂ x u = x u := by simp [zeroCoordsAtPlaces, hu]
    rw [hz, hxa j, (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S hSph hsph a).1 ha, ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot]
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S (Sof fo π t) hSph
    (fun a => (twistedForm_spec fo (π a).out.1 (π a).out.2.1 (t a)).1) hA
  obtain ⟨a0, hsa, hxa⟩ := hs v hv
  obtain ⟨b, hb, hab⟩ := hsa
  have key : ∀ i, ArtinGalois.Aut.Unr v (π (e i)).out.1.φ ∧
      b i = (roots (π (e i)).out.1 v).map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-(t (e i)) : ℝ) : ℂ) * I)) := by
    intro i
    have hf : Sph (π (e i)).out.1.φ := (π (e i)).out.2.1
    have hgs := twistedForm_spec fo (π (e i)).out.1 hf (t (e i))
    have hnear : Near (S.f i) (twF fo (π (e i)).out.1 hf (t (e i))) := (he i).2
    obtain ⟨hn, hse⟩ := near_sat (S.f i) _ (hSph i) hgs.1 hnear
    have hbg : ArtinGalois.Fam.SatAt v (twF fo (π (e i)).out.1 hf (t (e i))).φ (b i) :=
      satAt_form _ (S.f i) hn.symm hgs.1 (hSph i) (hse.mono fun u h a => (h a).symm) (hb i)
    obtain ⟨c, hc, hbc⟩ := tw_local (π (e i)).out.1 _ hf hgs.1 (t (e i)) hgs.2.2 v (b i) hbg
    have hro : roots (π (e i)).out.1 v = c := roots_eq tr np (π (e i)).out.1 hf v c hc
    refine ⟨?_, by rw [hro]; exact hbc⟩
    obtain ⟨ψ, hψ, hψ0, hψs⟩ := hc
    exact ⟨hf, ψ, hψ, hψ0, c, hψs⟩
  refine ⟨fun a => ?_, fun j hj => ?_⟩
  · have h := (key (e.symm a)).1
    have hea : e (e.symm a) = a := e.apply_symm_apply a
    rw [hea] at h; exact h
  have hb' : ∀ i, (b i).map (fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-S.x i) : ℝ) : ℂ)) = b i := fun i => by
    rw [hU i]; simp
  rw [hxa j, hab, ArtinGaloisProofs.WeakTransferDataEquality.ps_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp e
    (fun a => ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j))
  rw [hb' i, (key i).2, ps_map_mul, ← cpow_j, mul_comm]
  congr 2
  push_cast; ring

theorem kSgLoc : ArtinGalois.AutomorphicHeckeAnalysis.LiftLocalisationStrongMultiplicityOne := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LiftLocalisationStrongMultiplicityOne
  intro tr np fo tw k _ _ r Sg Sg₂ S x m π F hsub hx
  have hE : AdmissibleShiftSet Sg π x = AdmissibleShiftSet Sg₂ π (zeroCoordsAtPlaces Sg₂ x) := by
    ext t
    constructor
    · intro ht v hv
      have hv' : v ∉ Sg := fun h' => hv (hsub h')
      have hz : zeroCoordsAtPlaces Sg₂ x v = x v := by simp [zeroCoordsAtPlaces, hv]
      rw [hz]; exact ht v hv'
    · intro ht v hv
      by_cases hv2 : v ∈ Sg₂
      · exact local_at tr np fo hsub hx π ht hv
      · have hz : zeroCoordsAtPlaces Sg₂ x v = x v := by simp [zeroCoordsAtPlaces, hv2]
        have := ht v hv2
        rw [hz] at this; exact this
  unfold ArtinGalois.SliceCentralCharacter.lift
  change ∑ᶠ t ∈ AdmissibleShiftSet Sg π x, _ = ∑ᶠ t ∈ AdmissibleShiftSet Sg₂ π (zeroCoordsAtPlaces Sg₂ x), _
  rw [hE]

end ArtinGaloisProofs.SpectralLiftPlaceIndependence
