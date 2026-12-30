import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.Value
import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.EtaleFlatStalks

set_option autoImplicit false

namespace ArtinGalois.FA

theorem semilinearTrace_freeness_holds : ArtinGalois.FA.EtaleAlgebraLocallyFree := ArtinGaloisProofs.SemilinearTraceFreeCase.free_main

theorem semilinearTrace_value_holds : ArtinGalois.FA.TwistedTraceValue := ArtinGaloisProofs.SemilinearTraceFreeCase.val_main

end ArtinGalois.FA
