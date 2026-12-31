import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LocalExistence
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.BurnsideTheorem₂

theorem main (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (A : Subalgebra ℂ (Module.End ℂ M))
    (h : ∀ W : Submodule ℂ M, (∀ a ∈ A, ∀ y ∈ W, a y ∈ W) → W = ⊥ ∨ W = ⊤) : A = ⊤ := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact eq_top_iff.2 fun f _ => by
      have : f = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
      exact this ▸ A.zero_mem
  have : IsSimpleModule A M :=
    { eq_bot_or_eq_top := fun W => by
        rcases h (W.restrictScalars ℂ) (fun a ha y hy => W.smul_mem ⟨a, ha⟩ hy) with h1 | h1
        · exact Or.inl (((Submodule.restrictScalars_eq_bot_iff ℂ A M).1 h1))
        · exact Or.inr (((Submodule.restrictScalars_eq_top_iff ℂ A M).1 h1)) }
  refine eq_top_iff.2 fun f _ => ?_
  have hs := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ (A := A) (V := M)).2
  let F : Module.End (Module.End A M) M :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g x => by
        obtain ⟨c, rfl⟩ := hs g
        simp }
  classical
  let b := Module.finBasis ℂ M
  obtain ⟨r, hr⟩ := jacobson_density F (Finset.univ.image b)
  have : (r : Module.End ℂ M) = f := b.ext fun i =>
    (hr (b i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)).symm
  exact this ▸ r.2

end ArtinGaloisProofs.BurnsideTheorem₂

theorem ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds : ArtinGalois.CuspidalOccurrence.BurnsideSubalgebraEqTop := by
  unfold ArtinGalois.CuspidalOccurrence.BurnsideSubalgebraEqTop
  exact ArtinGaloisProofs.BurnsideTheorem₂.main
