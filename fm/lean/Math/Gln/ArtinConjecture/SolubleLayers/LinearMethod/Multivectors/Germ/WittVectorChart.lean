import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ClassicalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.CauchyEstimate
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.HeckeAlgebra
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Axis
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam hiding NatHyperfilter₂
open ArtinGaloisProofs.F9_germ Iwasawa Filter Polynomial
open DworkFamily.St (Ql)
open Main.LayerFamilies (pl place_surjective₃ natCast_mem_place_iff)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : Loci D c} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {R : Type} [CommRing R] {g : 𝓕.TT →+* R}

theorem exists_cover {p m : ℕ} [Fact p.Prime] {O : Fam.Coef p} {W G Λ : Type} [CommRing W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [CommRing Λ]
    (i : O.WW ≃+* W) (b : G ≃ₜ* Multiplicative (Fin m → ℤ_[p])) (s : Iwasawa W G →+* Λ) (fin : s.Finite) (inj : Function.Injective s) :
    ∃ wt : MvPowerSeries (Fin m) O.WW →+* Λ, wt.Finite ∧ Function.Injective wt ∧ (∀ w, wt (.C w) = s (algebraMap _ _ (i w))) ∧
      ∀ j, wt (1 + .X j) = s (of W (b.symm (.ofAdd (Pi.single j 1)))) := by
  let e := (coords W b).symm.toRingEquiv.toRingHom.comp (MvPowerSeries.map i.toRingHom)
  have bij : Function.Bijective e := (coords W b).symm.bijective.comp i.bijective.comp_left
  refine ⟨s.comp e, fin.comp (.of_surjective _ bij.2), inj.comp bij.1, fun w => ?_, fun j => ?_⟩ <;>
    exact congrArg s ((coords W b).symm_apply_eq.2 (by simp [MvPowerSeries.algebraMap_apply]))

variable (𝓕) in
theorem wittChartMap_of (g) : 𝓕.sW (of _ g) = 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) _ (of c.O g)) :=
  ((Algebra.TensorProduct.tmul_one_eq_one_tmul (R := WeightDiamondIwasawaAlgebra D c) (of c.O g)).trans (congrArg 𝓕.sW (mapCoeff_of (oW c) g))).symm

namespace Chart
end Chart
end ArtinSoluble.L.Multivectors.Germ
