import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.TransferStatement
import Mathlib.MeasureTheory.Constructions.Polish.Basic
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly

theorem lex_lt_iff' {m : ℕ} (x y : Fin m → ℝ) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

theorem lex_meas (m : ℕ) (e : Equiv.Perm (Fin m)) :
    MeasurableSet {t : Fin m → ℝ | toLex t ≤ toLex (t ∘ ⇑e)} := by
  have h : {t : Fin m → ℝ | toLex t ≤ toLex (t ∘ ⇑e)} = (⋂ a : Fin m, {t : Fin m → ℝ | t a = t (e a)}) ∪
      ⋃ i : Fin m, ((⋂ j : Fin m, ⋂ (_ : j < i), {t : Fin m → ℝ | t j = t (e j)}) ∩ {t | t i < t (e i)}) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    rw [le_iff_lt_or_eq]
    constructor
    · rintro (h | h)
      · obtain ⟨i, hi, hlt⟩ := (lex_lt_iff' _ _).1 h
        exact Or.inr ⟨i, fun j hj => hi j hj, hlt⟩
      · left; intro a; exact congrFun (toLex.injective h) a
    · rintro (h | ⟨i, hi, hlt⟩)
      · right; exact congrArg toLex (funext h)
      · exact Or.inl ((lex_lt_iff' _ _).2 ⟨i, fun j hj => hi j hj, hlt⟩)
  rw [h]
  refine MeasurableSet.union (MeasurableSet.iInter fun a => measurableSet_eq_fun (measurable_pi_apply a)
    (measurable_pi_apply (e a))) (MeasurableSet.iUnion fun i => MeasurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply j)
        (measurable_pi_apply (e j))) (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply (e i))))

theorem borelSection_exists : BorelSectionOrbits := by
  intro m Y _ _ _ _ G D hD exists_place_above₆
  classical
  set W : Set (Fin m → ℝ) := {t | ∀ e ∈ G, toLex t ≤ toLex (t ∘ ⇑e)} with hWdef
  have hWm : MeasurableSet W := by
    have : W = ⋂ e ∈ (G : Set (Equiv.Perm (Fin m))), {t | toLex t ≤ toLex (t ∘ ⇑e)} := by
      ext t; simp [W]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun e _ => lex_meas m e
  have hex : ∀ t : Fin m → ℝ, ∃ e ∈ G, t ∘ ⇑e ∈ W := by
    intro t
    obtain ⟨e, he, hmin⟩ := (Set.toFinite (G : Set (Equiv.Perm (Fin m)))).toFinset.exists_min_image
      (fun e => toLex (t ∘ ⇑e)) ⟨1, by simp [G.one_mem]⟩
    have he' : e ∈ G := by simpa using he
    refine ⟨e, he', fun e' he'' => ?_⟩
    have := hmin (e * e') (by simpa using G.mul_mem he' he'')
    simpa [Function.comp_assoc, Equiv.Perm.coe_mul] using this
  have hinv : ∀ t, ∀ e ∈ G, D (t ∘ ⇑e) = D t := fun t e he => ((exists_place_above₆ t (t ∘ ⇑e)).2 ⟨e, he, rfl⟩).symm
  have hinj : Set.InjOn D W := by
    intro t ht t' ht' h
    obtain ⟨e, he, rfl⟩ := (exists_place_above₆ t t').1 h
    have h1 := ht e he
    have h2 := ht' e⁻¹ (G.inv_mem he)
    have h3 : (t ∘ ⇑e) ∘ ⇑e⁻¹ = t := by funext a; simp
    rw [h3] at h2
    exact toLex.injective (le_antisymm h1 h2)
  have hE := hD.continuousOn.measurableEmbedding hWm hinj
  have hrange : Set.range (W.domRestrict D) = Set.range D := by
    ext y; constructor
    · rintro ⟨⟨t, _⟩, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨e, he, hW⟩ := hex t
      exact ⟨⟨t ∘ ⇑e, hW⟩, hinv t e he⟩
  refine ⟨Function.extend (W.domRestrict D) (fun w : W => (w : Fin m → ℝ)) (fun _ => 0),
    hE.measurable_extend measurable_subtype_coe measurable_const, hrange ▸ hE.measurableSet_range, ?_⟩
  intro y hy
  rw [← hrange] at hy
  obtain ⟨w, rfl⟩ := hy
  rw [hE.injective.extend_apply]
  rfl
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
