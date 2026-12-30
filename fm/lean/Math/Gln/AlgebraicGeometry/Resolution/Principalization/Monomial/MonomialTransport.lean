import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSmoothCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

theorem TransportPackage.of_flat (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (hT : T.Valid) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullbackGen Y k' q g).Valid)
    (hord : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), orderAt (A.comap g) y = orderAt A (g y)) :
    TransportPackage T Y k' q g := by
  refine ⟨?_, ?_, ?_, hord⟩
  · exact fun J 𝒞 h𝒞 hop => hGeom.flat_comap_center T hT Y k' q g hT' J 𝒞 h𝒞 hop
  · exact fun J => hGeom.flat_components_down T hT Y k' q g hT' J
  · exact fun J => hGeom.flat_components_up T hT Y k' q g hT' J

theorem TransportPackage.of_smooth (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (hT : T.Valid) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.structMap = q)
    (hT' : (T.pullbackAlong Y q g).Valid) :
    TransportPackage T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hT.smooth
  have hval : (T.pullbackGen Y T.base q g).Valid := by
    rw [MarkedTriple.pullbackGen_eq_pullbackAlong]
    exact hT'
  refine TransportPackage.of_flat hGeom T hT Y T.base q g hval ?_
  intro A y
  exact orderAt_comap T.base T.structMap g A y

theorem keyUnderSmoothLocal_of_geomInputs (hGeom : MonomialGeomInputs.{u}) :
    KeyUnderSmoothLocal.{u} := by
  refine keyUnderSmoothLocal_of_transportPackages hGeom ?_
  intro T hT Y q h hsm hq hT'
  have : AlgebraicGeometry.Smooth h := hsm
  exact TransportPackage.of_smooth hGeom T hT.valid Y q h hq hT'.valid

theorem keyUnderSmooth_of_geomInputs (hGeom : MonomialGeomInputs.{u}) :
    KeyUnderSmooth.{u} :=
  keyUnderSmooth_of_local (keyUnderSmoothLocal_of_geomInputs hGeom)

end MonomialStep

end Hironaka

end
