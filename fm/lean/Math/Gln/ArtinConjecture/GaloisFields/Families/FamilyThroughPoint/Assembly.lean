import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.Parts
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_21g
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem toA (C : Cx D c H) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (Z : Cmp D c)
    (h : IsFamilyThroughForm C χ0 φ0 Z) : IsLocalFiniteAnchorFamily C χ0 φ0 Z := by
  obtain ⟨a1, a2, a3, a4, x0, hx, hJ, -⟩ := h
  exact ⟨a1, a2, a3, a4, x0, hx, hJ⟩

theorem isFamilyThroughForm_of_dense_toral (C : Cx D c H) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (Z : Cmp D c)
    (hA : IsLocalFiniteAnchorFamily C χ0 φ0 Z) (hC : HasDenseClassicalPoints C Z) (hD : HasToralClassicalPoints C χ0 φ0 Z) : IsFamilyThroughForm C χ0 φ0 Z := by
  obtain ⟨a1, a2, a3, a4, x0, hx, hJ⟩ := hA
  exact ⟨a1, a2, a3, a4, x0, hx, hJ, hC.1, hC.2, hD⟩

end ArtinGaloisProofs.f2_21g

theorem ArtinGalois.Fam.anchorFamilyTheoremOfParts_holds : ArtinGalois.Fam.AnchorFamilyTheoremOfParts := by
  unfold ArtinGalois.Fam.AnchorFamilyTheoremOfParts
  intro hx hy hz B D c H C h0 hOK hG χ0 φ0 hA hS hO hU hI
  obtain ⟨Z, hZA, hFk, huniq⟩ := hx B D c H C h0 hOK hG χ0 φ0 hA hS hO hU hI
  have hC := hy B D c H C h0 hOK hG χ0 φ0 hA hS hO hU hI Z hZA
  have hD := hz B D c H C h0 hOK hG χ0 φ0 hA hS hO hU hI Z hZA hC
  exact ⟨Z, ArtinGaloisProofs.f2_21g.isFamilyThroughForm_of_dense_toral C χ0 φ0 Z hZA hC hD, hFk,
    fun Z' h' => huniq Z' (ArtinGaloisProofs.f2_21g.toA C χ0 φ0 Z' h')⟩
