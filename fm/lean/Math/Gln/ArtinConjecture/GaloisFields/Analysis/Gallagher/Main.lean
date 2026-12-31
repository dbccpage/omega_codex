import Gln.ArtinConjecture.GaloisFields.Analysis.Gallagher.GallagherLemma
import Gln.ArtinConjecture.GaloisFields.Analysis.Gallagher.ShortSum
set_option autoImplicit false
namespace ArtinGalois.MeanValueTheory

theorem gallagher_holds : ArtinGalois.MeanValueTheory.Gallagher := ArtinGaloisProofs.GallagherWindowSum.gallagher

theorem shortSum_holds : ArtinGalois.MeanValueTheory.ShortSum := fun _ => ArtinGaloisProofs.GallagherWindowSum.short_sum

end ArtinGalois.MeanValueTheory
