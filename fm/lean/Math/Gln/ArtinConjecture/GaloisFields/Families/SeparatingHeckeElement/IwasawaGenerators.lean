import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.IntegerCoordinates
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.IwasawaCoefficientMap
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoefficientChange
open ArtinGalois.Fam ArtinGaloisProofs.CoefficientEnlargement₂
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000
variable {B : Base}

section iw
variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem mapCoeff_inj {c c' : Coef B} (hc : c.Ep ≤ c'.Ep) :
    Function.Injective (ArtinSoluble.Iwasawa.mapCoeff G (Coef.inc hc)) := by
  intro x y hxy
  refine ArtinSoluble.Iwasawa.ext fun U => ?_
  have h1 := congrArg (ArtinSoluble.Iwasawa.proj U) hxy
  rw [ArtinSoluble.Iwasawa.proj_mapCoeff, ArtinSoluble.Iwasawa.proj_mapCoeff] at h1
  ext m
  have h2 := congrArg (fun z => MonoidAlgebra.coeff z m) h1
  simp only [MonoidAlgebra.coeff_mapRingHom] at h2
  have h3 := congrArg (fun z : c'.O => (z : Ql B.p)) h2
  exact h3

def lvl {A A' : Type} [CommRing A] [CommRing A'] (g : A →+ A') (U : OpenSubgroup G)
    (z : ArtinSoluble.Iwasawa.Level A U) : ArtinSoluble.Iwasawa.Level A' U :=
  MonoidAlgebra.ofCoeff (Finsupp.mapRange g (map_zero g) z.coeff)

theorem lvl_trans {A A' : Type} [CommRing A] [CommRing A'] (g : A →+ A') {U V : OpenSubgroup G} (h : U ≤ V)
    (z : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.transition A' h (lvl g U z) = lvl g V (ArtinSoluble.Iwasawa.transition A h z) := by
  ext m
  simp only [lvl, ArtinSoluble.Iwasawa.transition, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain,
    MonoidAlgebra.coeff_ofCoeff]
  rw [Finsupp.mapDomain_mapRange]
  exact map_add g

def iwasawaMapCoeff {A A' : Type} [CommRing A] [CommRing A'] (g : A →+ A') (x : ArtinSoluble.Iwasawa A G) : ArtinSoluble.Iwasawa A' G :=
  ArtinSoluble.Iwasawa.mk (fun U => lvl g U (ArtinSoluble.Iwasawa.proj U x)) fun U V h => by
    rw [lvl_trans, ArtinSoluble.Iwasawa.transition_proj]

theorem iwasawa_exists_eq_sum_mul_mapCoeff {c c' : Coef B} (hc : c.Ep ≤ c'.Ep) {k : ℕ} (E : Fin k → c'.O) (crd : Fin k → (c'.O →+ ℤ_[B.p]))
    (hE : ∀ x, x = ∑ i, zO c' (crd i x) * E i) (x : ArtinSoluble.Iwasawa c'.O G) :
    ∃ X : Fin k → ArtinSoluble.Iwasawa c.O G,
      x = ∑ i, algebraMap c'.O _ (E i) * ArtinSoluble.Iwasawa.mapCoeff G (Coef.inc hc) (X i) := by
  refine ⟨fun i => ArtinSoluble.Iwasawa.mapCoeff G (zO c) (iwasawaMapCoeff (crd i) x), ArtinSoluble.Iwasawa.ext fun U => ?_⟩
  rw [map_sum]
  ext m
  refine congrArg Subtype.val ?_
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [map_mul, ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.proj_mapCoeff, QuotientGroup.mk_one,
    MonoidAlgebra.coeff_single_one_mul, MonoidAlgebra.coeff_mapRingHom]
  conv_lhs => rw [hE ((ArtinSoluble.Iwasawa.proj U x).coeff m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  rfl
end iw

end ArtinGaloisProofs.IwasawaCoefficientChange
