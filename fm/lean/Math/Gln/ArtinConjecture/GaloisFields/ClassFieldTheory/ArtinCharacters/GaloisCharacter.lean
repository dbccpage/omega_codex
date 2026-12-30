import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false
variable {F : DworkFamily.St.Fld} [NumberField F] {ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ}

example : CharactersWithLocalConditions.Gal F = DworkFamily.St.Gal F := rfl

def chi (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ) (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ↥(CharactersWithLocalConditions.Gal F) →* ℂˣ where
  toFun g := Matrix.GeneralLinearGroup.det (ρ g.1)
  map_one' := by
    show Matrix.GeneralLinearGroup.det (ρ 1) = 1
    rw [ArtinGaloisProofs.e_loc3.map_one' hρ, map_one]
  map_mul' a b := by
    show Matrix.GeneralLinearGroup.det (ρ (a.1 * b.1)) = _
    rw [hρ.1 a.1 a.2 b.1 b.2, map_mul]

theorem chi_val (hρ : ArtinGalois.Aut.ArtinRep F ρ) (g : ↥(CharactersWithLocalConditions.Gal F)) : ((chi ρ hρ g : ℂˣ) : ℂ) = (ρ g.1).val.trace := by
  show (Matrix.GeneralLinearGroup.det (ρ g.1) : ℂ) = _
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one, Matrix.trace_fin_one]

theorem chi_cont (hρ : ArtinGalois.Aut.ArtinRep F ρ) : Continuous (chi ρ hρ) := by
  have c0 : Continuous fun g : ↥(CharactersWithLocalConditions.Gal F) => ((ρ g.1 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) :=
    hρ.2.comp_continuous continuous_subtype_val (fun g => g.2)
  have c1 : Continuous fun g : ↥(CharactersWithLocalConditions.Gal F) => ((chi ρ hρ g : ℂˣ) : ℂ) := by
    have : (fun g : ↥(CharactersWithLocalConditions.Gal F) => ((chi ρ hρ g : ℂˣ) : ℂ)) = fun g => ((ρ g.1 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det := by
      funext g; exact Matrix.GeneralLinearGroup.val_det_apply _
    rw [this]; exact c0.matrix_det
  refine Units.continuous_iff.2 ⟨c1, ?_⟩
  have e : (fun g : ↥(CharactersWithLocalConditions.Gal F) => ((chi ρ hρ g)⁻¹ : ℂˣ).val) = (fun g => ((chi ρ hρ g : ℂˣ) : ℂ)) ∘ fun g => g⁻¹ := by
    funext g; simp only [Function.comp, map_inv]
  rw [e]; exact c1.comp continuous_inv

theorem chi_fin (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ∃ r : ℕ, 0 < r ∧ ∀ g, chi ρ hρ g ^ r = 1 := by
  have hf : (Set.range (chi ρ hρ)).Finite := by
    have h0 := ArtinGaloisProofs.e_loc3.finite_range hρ
    have h1 : Set.range (fun g => ((chi ρ hρ g : ℂˣ) : ℂ)) ⊆ Matrix.det '' (Set.image (fun g => (ρ g).val) (DworkFamily.St.Gal F : Set DworkFamily.St.AbsGaloisRat)) := by
      rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨g.1, g.2, rfl⟩, (Matrix.GeneralLinearGroup.val_det_apply _).symm⟩
    have h2 := (h0.image Matrix.det).subset h1
    exact Set.Finite.of_finite_image (by rwa [← Set.range_comp]) (fun a _ b _ h => Units.ext h)
  have : Finite (chi ρ hρ).range := by
    have e : ((chi ρ hρ).range : Set ℂˣ) = Set.range (chi ρ hρ) := MonoidHom.coe_range _
    exact Set.Finite.to_subtype (s := ((chi ρ hρ).range : Set ℂˣ)) (e ▸ hf)
  refine ⟨Nat.card (chi ρ hρ).range, Nat.card_pos, fun g => ?_⟩
  have := pow_card_eq_one' (G := (chi ρ hρ).range) (x := ⟨_, g, rfl⟩)
  exact congrArg Subtype.val this

theorem eta_ex (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ∃ η : AutomorphicRepresentationsGL.Hecke F, AutomorphicRepresentationsGL.IsArt (chi ρ hρ) η ∧ η.cusp.Unitary := by
  obtain ⟨η, a⟩ := AutomorphicRepresentationsGL.exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity (chi_cont hρ)
  obtain ⟨r, r0, hr⟩ := chi_fin hρ
  refine ⟨η, a, (AutomorphicRepresentationsGL.Hecke.unitary_iff η).2 fun x => ?_⟩
  have h := AutomorphicRepresentationsGL.IsArt.pow (chi_cont hρ) a r hr x
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) r0.ne').1 (by rw [← norm_pow, ← Units.val_pow_eq_pow_val, h]; simp)

end ArtinGaloisProofs.ClassFieldTheoryCharacters
