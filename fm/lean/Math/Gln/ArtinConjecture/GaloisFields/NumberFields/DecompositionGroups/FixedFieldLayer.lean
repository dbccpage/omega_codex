import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.FrobeniusWeilElement
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField DworkFamily.St
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.decLayer

theorem layer {F L M₀ : Fld} [NumberField F] [NumberField L] [NumberField M₀] (h : F ≤ L)
    (hfin : FiniteDimensional ℚ L) (hgal : letI := ArtinGalois.alg h; IsGalois F L) (u : RamanujanSelberg.Pl F)
    (hu : ArtinGalois.BrauerParameterFamilies.UnrIn F L h u) (i : Qb →+* (lf u).Kb) (hi : RegularReciprocity.St.Over u i) (hM₀ : F ≤ M₀)
    (hG : Gal M₀ = Subgroup.closure {g | g ∈ Gal F ∧ ∃ w, RegularReciprocity.St.IsWeilGroupImage i w g} ⊔ Gal L) :
    ArtinGalois.FieldTowers.ALayer F L M₀ := by
  letI := ArtinGalois.alg h
  haveI := hgal
  have hLF : Gal L ≤ Gal F := CharactersWithLocalConditions.Gal_anti h
  have hLM : Gal L ≤ Gal M₀ := hG ▸ le_sup_right
  have hML : M₀ ≤ L := fun x hx => CharactersWithLocalConditions.mem_of_fixed fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hLM hg) x hx
  refine ⟨hM₀, hML, 1, ?_⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
  have hal : ∀ x : F, ((algebraMap F L x : L) : Qb) = (x : Qb) := fun _ => rfl
  let f := ArtinGaloisProofs.CyclicStepCharacters.R hal
  let X : Set (L ≃ₐ[F] L) := {σ | ∃ (g : AbsGaloisRat) (hg : g ∈ F.fixingSubgroup),
    (g ∈ Gal F ∧ ∃ w, RegularReciprocity.St.IsWeilGroupImage i w g) ∧ f ⟨g, hg⟩ = σ}
  have hX : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x := by
    rintro _ ⟨γ, hγ, ⟨-, w, hw⟩, rfl⟩ _ ⟨δ, hδ, ⟨-, w₁, hw₁⟩, rfl⟩
    have hc := ArtinGalois.CharacterRestrictionTraces.decComm_holds F L h hfin hgal u hu i hi w w₁ γ δ hw hw₁
    have hcF : γ * δ * γ⁻¹ * δ⁻¹ ∈ F.fixingSubgroup :=
      mul_mem (mul_mem (mul_mem hγ hδ) (inv_mem hγ)) (inv_mem hδ)
    have h1 := (ArtinGaloisProofs.CyclicStepCharacters.R_eq_one hal ⟨_, hcF⟩).2 hc
    rw [show (⟨γ * δ * γ⁻¹ * δ⁻¹, hcF⟩ : F.fixingSubgroup) =
        ⟨γ, hγ⟩ * ⟨δ, hδ⟩ * (⟨γ, hγ⟩ : F.fixingSubgroup)⁻¹ * (⟨δ, hδ⟩ : F.fixingSubgroup)⁻¹ from rfl,
      map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    exact commutatorElement_eq_one_iff_mul_comm.1 h1
  let C := Subgroup.closure X
  have h1 : C ≤ Subgroup.centralizer X := (Subgroup.closure_le _).2 fun x hx =>
    Subgroup.mem_centralizer_iff.2 fun y hy => hX y hy x hx
  have h2 : C ≤ Subgroup.centralizer (C : Set (L ≃ₐ[F] L)) := (Subgroup.closure_le _).2 fun x hx =>
    Subgroup.mem_centralizer_iff.2 fun y hy => (Subgroup.mem_centralizer_iff.1 (h1 hy) x hx).symm
  let T : Subgroup AbsGaloisRat := (C.comap f).map (F.fixingSubgroup).subtype
  have hT : Gal M₀ ≤ T := by
    rw [hG]
    refine sup_le ((Subgroup.closure_le _).2 fun g hg => ⟨⟨g, hg.1⟩, Subgroup.subset_closure ⟨g, hg.1, hg, rfl⟩, rfl⟩)
      fun l hl => ⟨⟨l, hLF hl⟩, ?_, rfl⟩
    show f ⟨l, hLF hl⟩ ∈ C
    rw [(ArtinGaloisProofs.CyclicStepCharacters.R_eq_one hal _).2 hl]
    exact C.one_mem
  intro a ha b hb
  obtain ⟨a', ha', rfl⟩ := hT ha
  obtain ⟨b', hb', rfl⟩ := hT hb
  have hab : f a' * f b' = f b' * f a' := Subgroup.mem_centralizer_iff.1 (h2 hb') _ ha'
  have h3 : f (a' * b' * a'⁻¹ * b'⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact commutatorElement_eq_one_iff_mul_comm.2 hab
  exact (ArtinGaloisProofs.CyclicStepCharacters.R_eq_one hal _).1 h3

end ArtinGaloisProofs.decLayer
