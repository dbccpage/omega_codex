import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open LocallySymmetricDeRham (IsIsotypicVector OpenLev latticeImage)
variable {Y V ι δ : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V] (i : Y →ₗ[ℂ] (Finset ι × δ → V)) (Zs : Submodule ℂ V)

def harm (k : ℕ) : Submodule ℂ Y where
  carrier := {y | (∀ p, i y p ∈ Zs) ∧ ∀ p, p.1.card ≠ k → i y p = 0}
  zero_mem' := ⟨fun _ => by rw [map_zero]; exact Zs.zero_mem, fun _ _ => by rw [map_zero]; rfl⟩
  add_mem' a b := ⟨fun p => by rw [map_add]; exact Zs.add_mem (a.1 p) (b.1 p), fun p h => by rw [map_add, Pi.add_apply, a.2 p h, b.2 p h, add_zero]⟩
  smul_mem' c _ a := ⟨fun p => by rw [map_smul]; exact Zs.smul_mem c (a.1 p), fun p h => by rw [map_smul, Pi.smul_apply, a.2 p h, smul_zero]⟩

end ArtinSoluble.X.CuspidalCohomology
