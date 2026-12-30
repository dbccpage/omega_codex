import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.ContinuousModelVanishing
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Newton ArtinGalois.B8
namespace ArtinGalois.Sel
def ToC : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] (δ s : Qb) (F : Fld)
  (ι : Type) (Q : ℕ → FrobeniusTameData ι) (r0 : Rep p (OE E)) (d : ι → A) (ρ : (ℕ → G) → GL (Fin p) A), FiniteDimensional ℚ_[p] E →
  FiniteDimensional E A → DeformationOfType E A δ s F Q r0 d ρ → ArtinGalois.BNodes33.IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ
def ImpToC : Prop := ∀ C : ArtinSoluble.Main.Cond, ArtinSoluble.Main.ImpLarge C → ArtinGalois.BNodes33.ImpLargeC C
def IntegralModelContinuityTransfer : Prop := ArtinGalois.BNodes.ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => ArtinGalois.BImp.PropB8_2 d10) →
  ArtinGalois.BNodes.ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ _ d10 => ArtinGalois.BNodes33.PropB8_2c d10
def RigidityOfContinuousRigidity : Prop := ∀ C : ArtinSoluble.Main.Cond, ArtinGalois.BNodes33.LemmaB8_1Lc C → ArtinGalois.BNodes3.LemmaB8_1L C
end ArtinGalois.Sel
