import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.OperatorStatements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem nebentypusInvUnit_congr {x y : FiniteAdelicGL₁₁ D} (h1 : normDetCharacter D x = normDetCharacter D y) (h2 : logLowerBlockDet D 0 x = logLowerBlockDet D 0 y) :
    nebentypusInvUnit D c x = nebentypusInvUnit D c y := by
  simp only [nebentypusInvUnit, h1, h2]

theorem normDetCharacter_congr {x y : FiniteAdelicGL₁₁ D}
    (hP : ∀ w, D.LiesAbovePlaceSet₂ D.P w → lowerBlockDet D (D.N - 1) (atW D w x) = lowerBlockDet D (D.N - 1) (atW D w y)) :
    normDetCharacter D x = normDetCharacter D y := by
  unfold normDetCharacter
  exact finprod_congr fun w => finprod_congr fun hw => by rw [hP w hw]

theorem logD_congr {x y : FiniteAdelicGL₁₁ D}
    (hR : ∀ w, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ 0) w → lowerBlockDet D (B.b + 1) (atW D w x) = lowerBlockDet D (B.b + 1) (atW D w y)) :
    logLowerBlockDet D 0 x = logLowerBlockDet D 0 y := by
  unfold logLowerBlockDet
  exact finprod_congr fun w => finprod_congr fun hw => by rw [hR w hw]

theorem algebraicPart_eq_of_det_eq (χ : Arith D) {x y : FiniteAdelicGL₁₁ D}
    (hP : ∀ w, D.LiesAbovePlaceSet₂ D.P w → lowerBlockDet D (D.N - 1) (atW D w x) = lowerBlockDet D (D.N - 1) (atW D w y)) :
    ArtinGalois.Fam.algebraicNebentypusPart χ x = ArtinGalois.Fam.algebraicNebentypusPart χ y := by
  unfold ArtinGalois.Fam.algebraicNebentypusPart
  exact finprod_congr fun i => finprod_congr fun hi => by rw [hP _ hi]

theorem twist_eq_of_algebraicPart_eq_of_nebentypus_eq (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (χ : Arith D) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ)
    (hε : ∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p))
    (hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ u ∈ LevelSubgroup D 0 cc, (ε u : Ql B.p) * ArtinGalois.Fam.algebraicNebentypusPart χ u ^ s = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0))
    {x y : FiniteAdelicGL₁₁ D} (hx : x ∈ LevelSubgroup D 0 cc) (hy : y ∈ LevelSubgroup D 0 cc) (halg : ArtinGalois.Fam.algebraicNebentypusPart χ x = ArtinGalois.Fam.algebraicNebentypusPart χ y)
    (hneb : nebentypusInvUnit D c x = nebentypusInvUnit D c y) : εA x = εA y := by
  obtain ⟨s, -, h⟩ := hs
  have ex := h x hx
  have ey := h y hy
  rw [halg, hneb] at ex
  have hne : f0 (nebentypusInvUnit D c y : LevelWeightDiamondAlgebra D c 0) ≠ 0 := fun h0 =>
    ((Units.map f0.toMonoidHom (nebentypusInvUnit D c y)).ne_zero) h0
  have ha : ArtinGalois.Fam.algebraicNebentypusPart χ y ^ s ≠ 0 := fun h0 => hne (by rw [← ey, h0, mul_zero])
  have e : (ε x : Ql B.p) = ε y := mul_right_cancel₀ ha (ex.trans ey.symm)
  apply Units.ext
  apply Subtype.ext
  rw [hε, hε]
  exact e

end ArtinGaloisProofs.WeightModuleCoefficientChange
