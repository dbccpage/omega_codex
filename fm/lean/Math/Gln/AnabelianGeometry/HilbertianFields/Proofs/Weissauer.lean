import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
import Gln.AnabelianGeometry.HilbertianFields.Proofs.Weissauerk1
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem weissauerTheorem_of_tiedRange (hilbertianOfTiedRange_of_hilbertianOfTied : HilbertianFields.HilbertianOfTiedRange) (fin : HilbertianFields.TiedOfFiniteDeterminingSet) (gal : HilbertianFields.GaloisGroupCompactOpenStabilizers) : HilbertianFields.WeissauerTheorem := by
  intro K N M _ _ _ _ _ _ _ hK h
  letI : Algebra K M := ((algebraMap N M).comp (algebraMap K N)).toAlgebra
  have : IsScalarTower K N M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := WeissauerExtension.normal_algebraicClosure_of_finite_over_normal K N M
  obtain ⟨B, S, n, h1, h2, h3⟩ := WeissauerExtension.exists_normal_moving_determined_by_finset K N M (AlgebraicClosure M) h
  exact hilbertianOfTiedRange_of_hilbertianOfTied K M (AlgebraicClosure M) hK (fin _ _ _ B S (fun x => ((gal K _).2 x).2) h1 h2 h3)

end HilbertianFields.HilbertianProofs
