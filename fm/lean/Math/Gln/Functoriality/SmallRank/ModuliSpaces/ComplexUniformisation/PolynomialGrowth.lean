import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Pseudocharacters
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ExtensionOfPoints
open MvPolynomial
namespace UnitarySimilitudeShimura

theorem polyGrowth : PolyGrowth := ExtensionOfPoints.polyGrowth'

theorem holReg : HolReg := by
  intro m D B _ _ _ _ x f C hx hfin hb hol
  let : Algebra (MvPolynomial (Fin m) ℂ) B := x.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun z => (x.commutes z).symm
  have : FaithfulSMul (MvPolynomial (Fin m) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 hx
  have : Module.Finite (MvPolynomial (Fin m) ℂ) B := hfin
  obtain ⟨b, c, hc, h⟩ := ExtensionOfPoints.holReg' (m := m) f C D hb
    (fun U s h1 h2 h3 => hol U s h1 (fun a ha i => congrFun (h2 a ha) i) h3)
  exact ⟨b, x c, fun h0 => hc (hx (by rw [h0, map_zero])),
    fun y hy => h y (by rw [← ExtensionOfPoints.pt_eval]; exact hy)⟩
end UnitarySimilitudeShimura
