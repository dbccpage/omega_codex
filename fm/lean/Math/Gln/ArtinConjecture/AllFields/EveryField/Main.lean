import Gln.ArtinConjecture.AllFields.EveryField.Assembly
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Supports
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Critical
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ChoiceExistence
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Ordinary
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
namespace ArtinAllFields.EF

theorem input (ord : Ordinary) (p : ℕ) [Fact p.Prime] : EveryFieldAutomorphy.Input p := by
  have 𝔫 (D : Setting p) := (ParallelLoci.nonempty_num D).some
  have V (D : Setting p) : An.Block D (𝔫 D) := Nonempty.some (by apply An.Block.nonempty)
  refine ⟨_, fun D T T' _ _ g => ?_, EveryFieldAutomorphy.supports V⟩
  have := Fact.mk D.B.seven_le
  obtain ⟨D', f, ⟨s⟩⟩ := LocalAtP.AuxiliaryFields.exists_seeds g
  obtain ⟨A, h⟩ := (ParallelLoci.Choice.nonempty ord (V D')).some.critAt ord s
  exact ⟨D', f, A, h.frequently.filter_mono inf_le_left⟩

theorem heads : ArtinGalois.Head.Main ∧ EF.Head := main_theorems_of_automorphyLifting_input (input ordinary)

end ArtinAllFields.EF
