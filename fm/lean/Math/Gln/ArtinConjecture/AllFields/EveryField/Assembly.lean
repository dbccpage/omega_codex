import Gln.ArtinConjecture.AllFields.EveryField.Assembly.Main
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Proportion
namespace ArtinAllFields.EF

theorem main_theorems_of_automorphyLifting_input (I : ∀ (p : ℕ) [Fact p.Prime], EveryFieldAutomorphy.Input p) : ArtinGalois.Head.Main ∧ EF.Head :=
  ⟨ArtinSoluble.L.heads.1, Top.main (EveryFieldAutomorphy.proportion I)⟩

end ArtinAllFields.EF
