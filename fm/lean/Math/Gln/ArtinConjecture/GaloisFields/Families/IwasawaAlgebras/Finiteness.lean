import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.IwasawaFiniteness
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebras.FiniteIndexPushforward
set_option autoImplicit false

theorem ArtinGalois.IwasawaAlgebraFiniteness.iwasawaFiniteOverFiniteIndex_holds : ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex := by
  unfold ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex
  intro p _ A W _ _ _ _ W₀ _ hfi _
  exact ArtinGaloisProofs.IwasawaPushforwardFinite.slices_finite (p := p) W₀ A
