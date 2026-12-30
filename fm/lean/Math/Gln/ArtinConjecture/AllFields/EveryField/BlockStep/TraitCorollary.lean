import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.OneTrait
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [CharZero 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {𝔅 : Type} [Ring 𝔅] [Algebra (ResidueField 𝔒) 𝔅]

theorem Step.on_trait (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (clear : P.Clear ((residue 𝔒).comp 𝔡.f)) (𝕄 : Tail 𝔒) {ϖ : 𝔒} (irr : Irreducible ϖ) (z : List (DeepModulusLetter C.S 𝔡.w.rings.Λ) →₀ 𝔒)
    (nil : NilOn (.span {(.C ϖ : DiscRing₂ 𝔒)}) (𝕄.cx.map (𝔡.proj P.B P.y P.π)) (𝕄.cx.map (evalWords (fun c => (.C c : DiscRing₂ 𝔒)) (𝔡.op P.B P.y P.π {true}) z : End _)))
    {v : DeepModulusLetter C.S 𝔯.Λ → 𝔅} (inner : P.Inner ((algebraMap 𝔒 (FractionRing 𝔒)).comp 𝔡.f) (algebraMap 𝔒 _) (residue 𝔒) v)
    (o : DeepModulusLetter C.S 𝔡.w.rings.Λ → DeepModulusLetter C.S 𝔯.Λ) (ho : ∀ ν, ∃ h, o ν = ⟨ν.T, ν.mdl, fun g => Iwasawa.integral (B := 𝔯.Λ) (G := ClassGroupModTorsion C.S) (ν.l g) 1, h⟩) :
    IsNilpotent (evalWords (residue 𝔒) (v ∘ o) z) :=
  ArtinAllFieldsProofs.DiscComplexOperators.on_trait P 𝔡 clear 𝕄 irr z nil inner o ho

end ArtinAllFields.EF.BlockStep₂
