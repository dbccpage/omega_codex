import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.ArithmeticDensity
import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.RootAtPoint
set_option autoImplicit false
open Filter Polynomial
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.HidaVanishing.n_join_holds : ArtinGalois.Fam.HidaVanishing.N_join := by
  unfold ArtinGalois.Fam.HidaVanishing.N_join
  intro h6 hC
  unfold ArtinGalois.Fam.HidaExistenceSeparation.SeparatingPolynomialVanishes
  intro _ hH hL hO hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap s P hS
  obtain ⟨Q, h2, hh2, hQ0, hG⟩ := hC hH hL hO hPD B D c 𝔊 φ0 𝓕 b Z hZ χ y Fs hA s hS.2.2.2.2
  obtain ⟨h1, hh1, hr6⟩ := h6 hH hL hO hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap s P hS
  have hx0 := ArtinGaloisProofs.HidaVanishing.pRx hH hL hO hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap s P hS
  have : IsDomain (WeightIwasawaAlgebra D b.c') := Function.Injective.isDomain (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) Z.inj
  have : Module.Finite (WeightIwasawaAlgebra D b.c') Z.Z := Z.fin
  have key : aeval (Z.ρ (𝓕.π s)) P = 0 := by
    refine ArtinGaloisProofs.HidaVanishing.core (Z.ρ (𝓕.π s)) P Q hS.1 ArtinGalois.Fam.HidaVanishing.IsArithmeticPoint (ArtinGaloisProofs.HidaVanishing.pDn hH.2.2.1 hH.2.2.2.1 B D b.c')
      (h1 * h2) (mul_ne_zero hh1 hh2) ?_ (y.comp Z.bB) (y (Z.bT (𝓕.π s))) hx0 hQ0
    intro x' hx' hxh r hr
    rw [map_mul, mul_ne_zero_iff] at hxh
    obtain ⟨y'', hocc, hab, hys⟩ := hr6 x' hx' hxh.1 r hr
    rcases hG x' hx' hxh.2 y'' hocc hab with hq | ⟨z, hz1, hz2⟩
    · left; rw [← hys]; exact hq
    · right
      refine ⟨z, hz1, ?_⟩
      rw [← hys, ← hz2]
      rfl
  have e1 : P.eval₂ Z.bB (Z.bT (𝓕.π s)) =
      algebraMap Z.Z Z.bar (P.eval₂ (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) (Z.ρ (𝓕.π s))) := by
    rw [hom_eval₂]
    rfl
  rw [e1, ← aeval_def, key, map_zero]
