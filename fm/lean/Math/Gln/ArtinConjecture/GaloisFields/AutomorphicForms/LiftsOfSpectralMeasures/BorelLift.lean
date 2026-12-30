import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.ShiftOrbits
import Gln.ForMathlib.Compatibility.MemLp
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

theorem measurable_cnt {m : ℕ} (π : Fin m → Form k) :
    Measurable fun t : Fin m → ℝ => (Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ) := by
  have h : (fun t : Fin m → ℝ => (Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ)) =
      fun t => ∑ e : Equiv.Perm (Fin m), if π ∘ e = π ∧ t ∘ e = t then (1 : ℂ) else 0 := by
    funext t
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h]
  refine Finset.measurable_sum _ fun e _ => Measurable.ite ?_ measurable_const measurable_const
  by_cases hp : π ∘ e = π
  · simp only [hp, true_and]
    exact measurableSet_eq_fun (CompatibilityTheory.measurable_pi_lambda _ fun a => measurable_pi_apply (e a)) measurable_id
  · simp only [hp, false_and, Set.setOf_false]; exact MeasurableSet.empty

theorem kSgBor : ArtinGalois.AutomorphicHeckeAnalysis.LiftAgreesWithBorel := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LiftAgreesWithBorel
  intro tr fo xm k _ _ r Sg m π F hF
  by_cases hU : ∀ v ∉ Sg, ∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ
  swap
  · refine ⟨0, measurable_const, fun S x _ => ?_⟩
    have hem : AdmissibleShiftSet Sg π x = ∅ := Set.eq_empty_of_forall_notMem fun t ht => hU fun v hv => (ht v hv).1
    unfold ArtinGalois.SliceCentralCharacter.lift
    change (0 : ℂ) = ∑ᶠ t ∈ AdmissibleShiftSet Sg π x, _
    rw [hem, finsum_mem_empty]
  set φ := MeasureTheory.embeddingReal (Fin m → ℝ) with hφdef
  have hφ : MeasurableEmbedding φ := MeasureTheory.measurableEmbedding_embeddingReal _
  set B : Set (Fin m → ℝ) := {t | ∀ e : Equiv.Perm (Fin m), Valid π e →
    ShiftedDataOffPlaces Sg π (Ash π e t) = ShiftedDataOffPlaces Sg π t → φ t ≤ φ (Ash π e t)} with hBdef
  have hBm : MeasurableSet B := by
    have : B = ⋂ e : Equiv.Perm (Fin m), {t | Valid π e → ShiftedDataOffPlaces Sg π (Ash π e t) = ShiftedDataOffPlaces Sg π t → φ t ≤ φ (Ash π e t)} := by
      ext t; simp [B]
    rw [this]; refine MeasurableSet.iInter fun e => ?_
    by_cases hv : Valid π e
    · have : {t | Valid π e → ShiftedDataOffPlaces Sg π (Ash π e t) = ShiftedDataOffPlaces Sg π t → φ t ≤ φ (Ash π e t)} =
          {t | ShiftedDataOffPlaces Sg π (Ash π e t) = ShiftedDataOffPlaces Sg π t}ᶜ ∪ {t | φ t ≤ φ (Ash π e t)} := by
        ext t; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]; tauto
      rw [this]
      exact (measurableSet_eq_fun ((measurable_shiftedDataOffPlaces Sg π).comp (measurable_Ash π e)) (measurable_shiftedDataOffPlaces Sg π)).compl.union
        (measurableSet_le hφ.measurable (hφ.measurable.comp (measurable_Ash π e)))
    · have : {t | Valid π e → ShiftedDataOffPlaces Sg π (Ash π e t) = ShiftedDataOffPlaces Sg π t → φ t ≤ φ (Ash π e t)} = Set.univ := by
        ext t; simp [hv]
      rw [this]; exact MeasurableSet.univ
  haveI : StandardBorelSpace B := hBm.standardBorel
  haveI : Countable (RamanujanSelberg.Pl k) := ArtinGaloisProofs.LuoRudnickSarnakBound₂.countable_finitePlaces₃ k
  let Ψ : B → Dat k := fun t => ShiftedDataOffPlaces Sg π t.1
  have hΨi : Function.Injective Ψ := by
    rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
    simp only [Ψ] at h
    have m1 : t ∈ AdmissibleShiftSet Sg π (ShiftedDataOffPlaces Sg π t) := (mem_admissibleShiftSet_iff Sg π hU _ t).2 (Px_Yf_eq_self Sg π t).symm
    have m2 : t' ∈ AdmissibleShiftSet Sg π (ShiftedDataOffPlaces Sg π t) := (mem_admissibleShiftSet_iff Sg π hU _ t').2 (h.symm.trans (Px_Yf_eq_self Sg π t).symm)
    obtain ⟨e, hve, he⟩ := fiber fo Sg π _ m1 m2
    obtain ⟨e', hve', he'⟩ := fiber fo Sg π _ m2 m1
    have l1 : φ t' ≤ φ t := by
      have := ht' e hve (by rw [← he, h]); rwa [← he] at this
    have l2 : φ t ≤ φ t' := by
      have := ht e' hve' (by rw [← he', h]); rwa [← he'] at this
    exact Subtype.ext (hφ.injective (le_antisymm l2 l1))
  have hΨ : MeasurableEmbedding Ψ := ((measurable_shiftedDataOffPlaces Sg π).comp measurable_subtype_coe).measurableEmbedding hΨi
  let cnt : (Fin m → ℝ) → ℂ := fun t => (Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ)
  have hcnt : Measurable cnt := measurable_cnt π
  let N : (Fin m → ℝ) → Equiv.Perm (Fin m) → ℂ := fun s e =>
    ((Finset.univ.filter fun e' => Valid π e' ∧ Ash π e' s = Ash π e s).card : ℂ)
  have hN : ∀ e, Measurable fun s => N s e := fun e => by
    have h : (fun s => N s e) = fun s => ∑ e' : Equiv.Perm (Fin m),
        if Valid π e' ∧ Ash π e' s = Ash π e s then (1 : ℂ) else 0 := by
      funext s; simp only [N]; rw [Finset.sum_boole]
    rw [h]
    refine Finset.measurable_sum _ fun e' _ => Measurable.ite ?_ measurable_const measurable_const
    by_cases hp : Valid π e'
    · simp only [hp, true_and]
      exact measurableSet_eq_fun (measurable_Ash π e') (measurable_Ash π e)
    · simp only [hp, false_and, Set.setOf_false]; exact MeasurableSet.empty
  let H : (Fin m → ℝ) → ℂ := fun s => ∑ e : Equiv.Perm (Fin m),
    if Valid π e ∧ ShiftedDataOffPlaces Sg π (Ash π e s) = ShiftedDataOffPlaces Sg π s then cnt (Ash π e s) * F (Ash π e s) / N s e else 0
  have hH : Measurable H := by
    refine Finset.measurable_sum _ fun e _ => Measurable.ite ?_ ?_ measurable_const
    · by_cases hp : Valid π e
      · simp only [hp, true_and]
        exact measurableSet_eq_fun ((measurable_shiftedDataOffPlaces Sg π).comp (measurable_Ash π e)) (measurable_shiftedDataOffPlaces Sg π)
      · simp only [hp, false_and, Set.setOf_false]; exact MeasurableSet.empty
    · exact ((hcnt.comp (measurable_Ash π e)).mul (hF.comp (measurable_Ash π e))).div (hN e)
  refine ⟨fun x => Function.extend Ψ (fun s => H s.1) 0 (DataProjectionOffPlaces Sg x),
    (hΨ.measurable_extend (hH.comp measurable_subtype_coe) measurable_const).comp (measurable_dataProjectionOffPlaces Sg),
    fun S x _ => ?_⟩
  show Function.extend Ψ (fun s => H s.1) 0 (DataProjectionOffPlaces Sg x) = lift Sg π F x
  unfold ArtinGalois.SliceCentralCharacter.lift
  change _ = ∑ᶠ t ∈ AdmissibleShiftSet Sg π x, cnt t * F t
  by_cases hne : (AdmissibleShiftSet Sg π x).Nonempty
  · obtain ⟨s, hs⟩ := hne
    have hfin : (AdmissibleShiftSet Sg π x).Finite :=
      (Set.finite_range (fun e : Equiv.Perm (Fin m) => Ash π e s)).subset fun t ht => by
        obtain ⟨e, _, he⟩ := fiber fo Sg π x ht hs
        exact ⟨e, he.symm⟩
    obtain ⟨s0, hs0, hmin⟩ := Set.exists_min_image (AdmissibleShiftSet Sg π x) φ hfin ⟨s, hs⟩
    have hY0 : ShiftedDataOffPlaces Sg π s0 = DataProjectionOffPlaces Sg x := (mem_admissibleShiftSet_iff Sg π hU x s0).1 hs0
    have hs0B : s0 ∈ B := fun e hv hy => hmin _ ((mem_admissibleShiftSet_iff Sg π hU x _).2 (hy.trans hY0))
    have hΨs : Ψ ⟨s0, hs0B⟩ = DataProjectionOffPlaces Sg x := hY0
    rw [← hΨs, hΨi.extend_apply]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    set D := Finset.univ.filter fun e => Valid π e ∧ ShiftedDataOffPlaces Sg π (Ash π e s0) = ShiftedDataOffPlaces Sg π s0 with hD
    have himg : hfin.toFinset = D.image (fun e => Ash π e s0) := by
      ext t
      simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, D]
      constructor
      · intro ht
        obtain ⟨e, hv, he⟩ := fiber fo Sg π x ht hs0
        exact ⟨e, ⟨hv, by rw [← he, (mem_admissibleShiftSet_iff Sg π hU x t).1 ht, hY0]⟩, he.symm⟩
      · rintro ⟨e, ⟨hv, hy⟩, rfl⟩
        exact (mem_admissibleShiftSet_iff Sg π hU x _).2 (hy.trans hY0)
    rw [himg]
    simp only [H]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_image' _ fun e he => ?_
    have hfil : (D.filter fun e' => Ash π e' s0 = Ash π e s0) =
        Finset.univ.filter fun e' => Valid π e' ∧ Ash π e' s0 = Ash π e s0 := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]
      have hy : ShiftedDataOffPlaces Sg π (Ash π e s0) = ShiftedDataOffPlaces Sg π s0 := (Finset.mem_filter.1 he).2.2
      constructor
      · rintro ⟨⟨hv, -⟩, h⟩; exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩; exact ⟨⟨hv, by rw [h, hy]⟩, h⟩
    have hterm : ∀ e' ∈ D.filter fun e' => Ash π e' s0 = Ash π e s0,
        cnt (Ash π e' s0) * F (Ash π e' s0) / N s0 e' = cnt (Ash π e s0) * F (Ash π e s0) / N s0 e := by
      intro e' he'
      have h' := (Finset.mem_filter.1 he').2
      simp only [N, h']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfil, nsmul_eq_mul]
    have hpos : ((Finset.univ.filter fun e' => Valid π e' ∧ Ash π e' s0 = Ash π e s0).card : ℂ) ≠ 0 := by
      have : e ∈ Finset.univ.filter fun e' => Valid π e' ∧ Ash π e' s0 = Ash π e s0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1, rfl⟩
      exact_mod_cast (Finset.card_pos.2 ⟨e, this⟩).ne'
    simp only [N]
    field_simp
  · have hem : AdmissibleShiftSet Sg π x = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    rw [hem, finsum_mem_empty, Function.extend_apply']
    · rfl
    · rintro ⟨s, hs⟩
      exact hne ⟨s.1, (mem_admissibleShiftSet_iff Sg π hU x s.1).2 hs⟩

end ArtinGaloisProofs.SpectralLiftPlaceIndependence
