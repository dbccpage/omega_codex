import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Assembly
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.BasePoint
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.EtalePoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem ArtinGalois.Fam.F12_one.n_join_holds : ArtinGalois.Fam.F12_one.N_join := by
  unfold ArtinGalois.Fam.F12_one.N_join
  exact fun hcont hlim hsel => ArtinGaloisProofs.F12_one.join ArtinGaloisProofs.F12_one.finiteOrderPointIsAnchor_holds ArtinGaloisProofs.F12_one.p_et hcont hlim hsel
