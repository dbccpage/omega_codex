import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicEquivalence
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory

theorem galoisActsAtLargeLevelOfInvariance_holds : GaloisActsAtLargeLevelOfInvariance := by
  intro hCore hAd hPerm hRestrictionMapsStabilizers hNeb hVR B D c W0 n 𝔞 h𝔞
  obtain ⟨c0, hc0⟩ := hNeb B D c n 𝔞 h𝔞
  refine ⟨c0, fun cc hcc hOp γ hγ hγ' hUin => ?_⟩
  obtain ⟨⟨a0, ha0⟩, auniq⟩ := hAd B D γ hγ
  obtain ⟨⟨P0, hPerm0, hP0⟩, puniq⟩ := hPerm B D c W0 γ hγ
  have hsub : ∀ u ∈ LevelSubgroup D n cc, gA D a0 γ u ∈ LevelSubgroup D n cc := fun u hu => hUin u hu a0 ha0.1
  obtain ⟨φ, hφ⟩ := hCore B D c W0 n 𝔞 cc γ hγ hγ' a0 P0 hP0 hOp ha0 hPerm0
    (hRestrictionMapsStabilizers B D n cc γ hγ a0 ha0 hsub) (hc0 cc hcc γ hγ a0 ha0 hsub)
    (fun v _ x _ => hVR B D W0 γ hγ a0 P0 v ha0 hPerm0 x)
  refine ⟨φ, fun a P hP ha hac hPa f g => ?_⟩
  obtain rfl : a = a0 := auniq a a0 ⟨ha, hac⟩ ha0
  obtain rfl : P = P0 := puniq P P0 hPa hPerm0
  exact hφ f g

end ArtinGalois.Fam
