import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.FormalBijection
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Exactness
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Regularity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Inclusion
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Shift
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂

theorem exists_tail (𝔒 : Type) [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] : Nonempty (Tail 𝔒) := by
  obtain ⟨sh, hnat, hright, hleft, hcomm⟩ := ArtinAllFieldsProofs.AdicTailFunctor.G_shift 𝔒
  exact ⟨{ G := ArtinAllFieldsProofs.AdicTailFunctor.TailFunctor 𝔒
           formal := fun N N' f hf => ArtinAllFieldsProofs.AdicTailFunctor.G_formal 𝔒 N N' f hf
           quot := fun N N' _ f c hc hs he => ArtinAllFieldsProofs.AdicTailFunctor.G_quot 𝔒 N N' f c hc hs he
           reg := fun N _ => ArtinAllFieldsProofs.AdicTailFunctor.G_reg 𝔒 N
           div := ArtinAllFieldsProofs.AdicTailFunctor.G_div 𝔒
           ι := ArtinAllFieldsProofs.AdicTailFunctor.ιG 𝔒
           s_ι := ArtinAllFieldsProofs.AdicTailFunctor.G_s_ι 𝔒
           ι_surj := fun N _ y hy => ArtinAllFieldsProofs.AdicTailFunctor.G_ι_surj 𝔒 N y hy
           ι_inj := fun N _ v w h => ArtinAllFieldsProofs.AdicTailFunctor.G_ι_inj 𝔒 N v w h
           shift := sh
           nat := hnat
           right := hright
           left := hleft
           comm := hcomm }⟩

end ArtinAllFields.EF.BlockStep₂
