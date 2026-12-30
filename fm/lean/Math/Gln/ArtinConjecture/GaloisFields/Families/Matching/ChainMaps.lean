import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.Nilpotence
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.InvertibleOperators
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MatchingChainMaps
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section gen
variable {R : Type} [CommRing R]

set_option maxHeartbeats 800000 in
theorem matches_fold {P X X' : CochainComplex (ModuleCat R) ℕ} {ι Ω : Type}
    (Uo : ι → (X ⟶ X)) (Uo' : ι → (X' ⟶ X')) (opP : Ω → (P ⟶ P)) (opX : Ω → (X ⟶ X)) (opX' : Ω → (X' ⟶ X'))
    (a : X ⟶ X') (b : X' ⟶ X) (l l' : List ι)
    (hab : a ≫ b = l.foldr (fun w g => Uo w ≫ g) (𝟙 X)) (hba : b ≫ a = l'.foldr (fun w g => Uo' w ≫ g) (𝟙 X'))
    (haU : ∀ j, Uo j ≫ a = a ≫ Uo' j) (hbU : ∀ j, Uo' j ≫ b = b ≫ Uo j) (hbO : ∀ ω, opX' ω ≫ b = b ≫ opX ω)
    (hc : ∀ j j', Uo j ≫ Uo j' = Uo j' ≫ Uo j) (hc' : ∀ j j', Uo' j ≫ Uo' j' = Uo' j' ≫ Uo' j)
    (hf : ∀ i, Finite (X.homology i)) (hf' : ∀ i, Finite (X'.homology i))
    (hM : Matches P X' ι Empty Uo' (fun e => e.elim) Ω opP opX') :
    Matches P X ι Empty Uo (fun e => e.elim) Ω opP opX := by
  have hinj : ∀ i, Set.InjOn (HomologicalComplex.homologyMap (b ≫ a) i).hom
      (InvertibleNilpotentSummand X' ι Empty Uo' (fun e => e.elim) i) := by
    intro i
    have := hf' i
    have : IsArtinian R (X'.homology i) := isArtinian_of_finite
    have h := (ArtinGaloisProofs.LevelMatchingDescent.fold_good Uo' (fun e : Empty => e.elim) (fun j : ι => j) hc' (fun _ k => k.elim) i l').2
    rw [hba]
    exact h
  have hsurj : ∀ i, ∀ x ∈ InvertibleNilpotentSummand X ι Empty Uo (fun e => e.elim) i, ∃ y ∈ InvertibleNilpotentSummand X ι Empty Uo (fun e => e.elim) i,
      (HomologicalComplex.homologyMap (a ≫ b) i).hom y = x := by
    intro i
    have := hf i
    have : IsArtinian R (X.homology i) := isArtinian_of_finite
    have h := ArtinGaloisProofs.LevelMatchingDescent.fold_onto Uo (fun e : Empty => e.elim) (fun j : ι => j) hc (fun _ k => k.elim) i l
    rw [hab]
    exact h
  exact ArtinGaloisProofs.LevelMatchingDescent.matches_down (κ := Empty) Uo (fun e : Empty => e.elim) Uo' (fun e : Empty => e.elim) opP opX opX'
    a b haU (fun k : Empty => k.elim) hbU (fun k : Empty => k.elim) hbO hinj hsurj hM

end gen

theorem cochainMap_comm₂ {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {Ug : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R Ug M} (ψ ψ' : Rep.of (EquivariantFunctionsRep D Ug ρ) ⟶ Rep.of (EquivariantFunctionsRep D Ug ρ))
    (h : ψ ≫ ψ' = ψ' ≫ ψ) : cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ := by
  exact ((groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map_comp ψ ψ').symm.trans
    ((congrArg (groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map h).trans
      ((groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map_comp ψ' ψ))

end ArtinGaloisProofs.MatchingChainMaps
