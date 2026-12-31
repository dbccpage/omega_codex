import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.CentralConvolution
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal

theorem reproducingFunctionOfAdmissible_holds : ArtinGalois.EllipticWhittakerLocal.ReproducingFunctionOfAdmissible := by
  unfold ArtinGalois.EllipticWhittakerLocal.ReproducingFunctionOfAdmissible
  intro hApp hAdm hCH N l v hN hP hU hC
  obtain ⟨E, hE, hvE, hcont, hstab⟩ := hAdm N l v hN hP hU hC
  obtain ⟨φ, hφ, hlim⟩ := hApp N hN
  obtain ⟨h, hh, hrep⟩ := hCH N E hE hcont φ hφ (fun w hw => hlim w (hcont w hw)) hstab v hvE
  exact ⟨h, hh.1, hh.2.1, hh.2.2, hrep⟩

end ArtinGalois.EllipticWhittakerLocal
