import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeResidue

open scoped Classical NumberField
open ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
set_option autoImplicit false

theorem ArtinGalois.JetResidueLattice.resAsm_holds : ArtinGalois.JetResidueLattice.ResAsm := by
  intro hQ hD U V hF
  have h1 := hQ U V hF
  have h2 := hD U V hF
  intro A _ _ _ hj π hπ ρ hρ
  exact h2 A hj π hπ ρ hρ (h1 A hj π hπ ρ hρ)
