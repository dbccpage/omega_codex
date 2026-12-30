import Gln.ArtinConjecture.GaloisFields.LFunctions.ArtinDedekind.GaloisExtensions
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArtinRepLocalWeilGroups
open DworkFamily.St (Qb Fld)

theorem galois_over (C : Type) [Field C] [NumberField C] :
    ∃ M : IntermediateField ℚ Qb, NumberField M ∧ IsGalois ℚ M ∧ Nonempty (C →+* M) := by
  let i : C →ₐ[ℚ] Qb := IsAlgClosed.lift
  let M : IntermediateField ℚ Qb := IntermediateField.normalClosure ℚ C Qb
  haveI hf : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ C Qb
  haveI : Normal ℚ M := normalClosure.normal ℚ C Qb
  exact ⟨M, ⟨⟩, ⟨⟩, ⟨i.toRingHom.codRestrict M fun x => i.fieldRange_le_normalClosure ⟨x, rfl⟩⟩⟩

theorem bot_hom_ext {L : Type} [Field L] [CharZero L] (f g : (⊥ : Fld) →+* L) : f = g := by
  refine RingHom.ext fun x => ?_
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 x.2
  have : x = (algebraMap ℚ (⊥ : Fld) q) := Subtype.ext hq.symm
  rw [this, eq_ratCast, map_ratCast, map_ratCast]

theorem setup (F C M : Type) [Field F] [NumberField F] [Field C] [NumberField C] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra F C] [Algebra C M] [Algebra F M] [IsScalarTower F C M] [NumberField (⊥ : Fld)] :
    ∃ (_ : Algebra (⊥ : Fld) F) (_ : Algebra (⊥ : Fld) M), IsScalarTower (⊥ : Fld) F M ∧ IsGalois (⊥ : Fld) M ∧
      IsGalois F M := by
  let e : (⊥ : Fld) →+* ℚ := (IntermediateField.botEquiv ℚ Qb).toRingEquiv.toRingHom
  let a1 : Algebra (⊥ : Fld) F := ((algebraMap ℚ F).comp e).toAlgebra
  let a2 : Algebra (⊥ : Fld) M := ((algebraMap ℚ M).comp e).toAlgebra
  refine ⟨a1, a2, .of_algebraMap_eq fun x => RingHom.congr_fun (bot_hom_ext _ ((algebraMap F M).comp (algebraMap _ F))) x,
    ?_, IsGalois.tower_top_of_isGalois ℚ F M⟩
  exact IsGalois.tower_top_of_isGalois ℚ (⊥ : Fld) M

theorem artinAll [NumberField (⊥ : Fld)] (h : Core (⊥ : Fld)) : ArtinGalois.Top.ArtinAll := by
  intro F L _ _ _ _ _ N ρ hc hI hne
  obtain ⟨M₀, hM₀, h1⟩ := ((ArtinSatoTate.openKer F L N ρ).1).1 hc
  let C : IntermediateField F L := IntermediateField.normalClosure F M₀ L
  haveI : FiniteDimensional F C := normalClosure.is_finiteDimensional F M₀ L
  haveI : Normal F C := normalClosure.normal F M₀ L
  haveI : IsGalois F C := ⟨⟩
  haveI : NumberField C := NumberField.of_module_finite F C
  let r : Gal(L/F) →* Gal(C/F) := AlgEquiv.restrictNormalHom C
  have hsu : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective _
  have hker : r.ker ≤ ρ.ker := fun g hg => by
    rw [IntermediateField.restrictNormalHom_ker] at hg
    exact h1 g (IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure M₀) hg)
  let ρ' : Gal(C/F) →* GL (Fin N) ℂ := MonoidHom.liftOfSurjective r hsu ⟨ρ, hker⟩
  have e : ρ'.comp r = ρ := MonoidHom.liftOfRightInverse_comp _ _ _ _
  have hI' : (ArtinSatoTate.rep ρ').IsIrreducible :=
    irred_down r hsu (ArtinSatoTate.rep ρ') (ArtinSatoTate.rep ρ) (fun g => by rw [show ArtinSatoTate.rep ρ g = ArtinSatoTate.rep (ρ'.comp r) g by rw [e]]; rfl) hI
  obtain ⟨M, hMn, hMg, ⟨j⟩⟩ := galois_over C
  let _ : Algebra C M := j.toAlgebra
  let _ : Algebra F M := (j.comp (algebraMap F C)).toAlgebra
  have : IsScalarTower F C M := .of_algebraMap_eq fun x => rfl
  obtain ⟨a1, a2, ht, hg, hgF⟩ := setup F C M
  let r' : Gal(M/F) →* Gal(C/F) := AlgEquiv.restrictNormalHom C
  have hsu' : Function.Surjective r' := AlgEquiv.restrictNormalHom_surjective _
  have hne'' : ρ'.comp r' ≠ 1 := fun e' => hne (by
    rw [← e]
    ext g : 1
    obtain ⟨x, hx⟩ := hsu' (r g)
    rw [MonoidHom.comp_apply, ← hx]
    exact DFunLike.congr_fun e' x)
  obtain ⟨Λ, hd, hL⟩ := artin_in h F (ρ'.comp r') (ArtinSatoTate.Up.irred_of_surj r' hsu' (ArtinSatoTate.rep ρ') _ (fun g => rfl) hI') hne''
  refine ⟨Λ, hd, ?_⟩
  have := l_up (M := L) ρ' (l_down (M := M) ρ' hL)
  rwa [show (AlgEquiv.restrictNormalHom C : Gal(L/F) →* Gal(C/F)) = r from rfl, e] at this

theorem dedekindAll [NumberField (⊥ : Fld)] (h : Core (⊥ : Fld)) : ArtinGalois.Top.DedekindAll := by
  intro F K _ _ _ _ _
  obtain ⟨M, hMn, hMg, ⟨j⟩⟩ := galois_over K
  let _ : Algebra K M := j.toAlgebra
  let _ : Algebra F M := (j.comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K M := .of_algebraMap_eq fun x => rfl
  obtain ⟨a1, a2, ht, hg, hgF⟩ := setup F K M
  exact dedekind_in (M := M) h F K

end ArtinGaloisProofs.ArtinRepLocalWeilGroups
