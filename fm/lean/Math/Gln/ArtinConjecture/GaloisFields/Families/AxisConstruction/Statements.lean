import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.F10_one
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

def TrivialCharacterAtOrigin₂ : Prop := ∀ [CanP], AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B)
  (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Seed A c φ0 → (∀ w, UnrAt w φ0) →
  ∀ χ : Arith D, IsForm 0 χ φ0 → IsOfFinOrder χ.μ → χ.μ = 1

def Zeta : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → AxisWeightMapUnique → TwistedFormsAreAnchors → CentralCharacterStatement →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Seed A c φ0 → (∀ w, UnrAt w φ0) →
  ∀ (𝔊 : Loci D c), Canon 𝔊 → ∀ 𝓕 : FamilyThroughAnchor 𝔊 φ0, 𝓕.χ0.IsOrigin →
  ∀ ζ, 𝓕.IsCen ζ → ∀ (s : AbsGaloisRat) (h : FamilyThroughAnchor.GaloisSubgroupOfK D), h.1 = ArtinSoluble.ofAbsGaloisRat B.p s →
  𝓕.IsInMaximalIdeal ((ζ h : 𝓕.TT) - (A.ω s : 𝓕.TT) ^ B.b)

def N_join : Prop := TrivialCharacterAtOrigin₂ → Zeta → FamilyAxisImplication
end ArtinGalois.Fam.F10_one
