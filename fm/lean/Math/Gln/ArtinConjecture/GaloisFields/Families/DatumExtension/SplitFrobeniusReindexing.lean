import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.UltrafilterReindexing
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.Splitting
set_option autoImplicit false

theorem ArtinGaloisProofs.rks_one.split_holds : ArtinGaloisProofs.rks_one.Split := ArtinGaloisProofs.SplitUltrafilterReindexing.split

theorem ArtinGaloisProofs.rks_one.frobEx_holds : ArtinGaloisProofs.rks_one.FrobEx := ArtinGaloisProofs.SplitUltrafilterReindexing.frobEx

theorem ArtinGaloisProofs.rks_one.reidx_holds : ArtinGaloisProofs.rks_one.InjectiveReindexing := ArtinGaloisProofs.SplitUltrafilterReindexing.reidx
