import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.FieldAndCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactToClassical
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped NumberField Matrix Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def Rel {k : Type} [Field k] [NumberField k] {n : ℕ} (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (φ : RamanujanSelberg.G k n → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop :=
  (∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (fun g => ψ (e.symm g)) ∈ π.1) ∧ ∀ ψ ∈ π.fin, (fun g => ψ (e g)) ∈ ArtinGalois.Aut.SatakeSpan φ
def ToCusp : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n), 0 < n → RamanujanSelberg.IsAdelicModelComparison e →
  (∀ φ, RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin n), π.Unitary ∧ Rel e φ π) ∧
  ∀ π : AutomorphicRepresentationsGL.Cusp k (Fin n), π.Unitary → ∀ ψ ∈ π.fin, ψ ≠ 0 →
    RamanujanSelberg.IsCuspForm (fun g => ψ (e g)) ∧ ArtinGalois.Aut.Sph (fun g => ψ (e g)) ∧ Rel e (fun g => ψ (e g)) π
def AutomorphicFormsCorrespondence : Prop := LocalCorrespondence.LLC ∧ ArtinGalois.TopN.LocExists ∧ ArtinGalois.TopN.LocUnique ∧ ArtinGalois.TopN.SatRec ∧ ToCusp
def StepInf : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (b κ : ℕ), f.n = 2 * b + 1 →
  ArtinGalois.Aut.Sph f.φ → ((∀ τ : k →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ ((stepWeights b κ).map fun a : ℤ => (a : ℂ))) → ArtinGalois.Aut.Step (κ : ℤ) f) ∧
    (ArtinGalois.Aut.Step (κ : ℤ) f → ∀ (τ : k →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → l = (stepWeights b κ).map fun a : ℤ => (a : ℂ))
def RecLoc : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F), 0 < n → RamanujanSelberg.IsCuspForm φ →
  ArtinGalois.Aut.Sph φ → ((ArtinGalois.Aut.Unr v φ ∨ ArtinGalois.Aut.IsSupercuspidalAt v φ) → ArtinGalois.Aut.NoMon v φ) ∧
    ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → (V.Unr → ArtinGalois.Aut.Unr v φ) ∧ (V.Irr ↔ ArtinGalois.Aut.IsSupercuspidalAt v φ)
def DihedralCocycleField : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) c B, IsDihedralCocycle d2 p c B →
  ∃ (M₀ : Fld) (σ : AbsGaloisRat), (∀ g, g ∈ Gal M₀ ↔ g ∈ Gal d2.kp ∧ c g = 0) ∧ FiniteDimensional ℚ M₀ ∧ TotReal M₀ ∧ σ ∈ Gal d2.k' ∧ c σ = 1 ∧
    Cosets d2.k (d2.k ⊔ M₀) (fun a : Fin p => σ ^ a.val) ∧ Cosets (d2.k' ⊔ d2.kp) (d2.k' ⊔ M₀) (fun a : Fin p => σ ^ a.val) ∧
    CycExt p (d2.k' ⊔ d2.kp) (d2.k' ⊔ M₀) ∧ IsCMSubfield (d2.k ⊔ M₀) ∧ UnrIn (d2.k ⊔ M₀) p ∧
    ∀ w : (Qb →+* Ql p) → ℤ, (∀ τ, ((p : ℤ) ^ 2 - 1) ∣ w τ) → KillsRoots d2.E (d2.k ⊔ M₀) d3.j w
structure BasePointRepresentation {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} (d3 : I3 p d1 d2) (κ : ℕ) (r : Rep p p) (B : Finset (Ideal Zb)) : Prop where
  ne : B.Nonempty
  pl : ∀ P ∈ B, P.IsMaximal ∧ (p : Zb) ∉ P ∧ DecompositionGroupAt P ⊓ Gal d2.kp ≤ Gal d2.k'
  rep : IsRep d2.k r
  conjSelfDual₂ : IsConjugateSelfDual₃ d2.k r
  step : HasStepHodgeTateWeights d2.k d3.b κ r
  red : RedIs d2.k r d3.residualCharpoly
  ind : ∃ (Mf : Fld) (ψ : Rep p 1) (s : Fin p → AbsGaloisRat), CycExt p (d2.k' ⊔ d2.kp) Mf ∧ Cosets (d2.k' ⊔ d2.kp) Mf s ∧ IsRep Mf ψ ∧
    (∀ P, Data.Over p P → ∀ j : Qb →+* Ql p, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j ψ)) ∧
    AutomorphyLiftingStatement.Iso (Gal (d2.k' ⊔ d2.kp)) r (IndRep s Mf ψ)
  crys : ∀ P, Data.Over p P → ∀ j : Qb →+* Ql p, Ind j P → IsCrystallineRep (localGaloisSubgroup j d2.k P) (pullbackToLocalGalois j r)
  unr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∀ P₀ ∈ B, ¬ LieOverSamePlace d2.kp P P₀) → RegularReciprocity.St.UnrAt d2.k P r
  irr : ∀ P : Ideal Zb, P.IsMaximal → (∃ P₀ ∈ B, LieOverSamePlace d2.kp P P₀) →
    AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc d2.k P) r ∧ (r '' (Ine P ⊓ Gal d2.k : Subgroup AbsGaloisRat)).Finite
  breakIffEqOne : ∀ j : Qb →+* Ql p, Ind j d3.v0 → ∀ i, Break (localGaloisSubgroup j d2.k d3.v0) (pullbackToLocalGalois j r) κ i ↔ i = 1
def TauEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ), 0 < κ → p ^ 2 - 1 ∣ κ →
  ∃ r B, BasePointRepresentation d3 κ r B
def PiLoc : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3),
  IsRep d2.k d4.r ∧ IsConjugateSelfDual₃ d2.k d4.r ∧ HasStepHodgeTateWeights d2.k d3.b d4.κ d4.r ∧ (∀ P, Data.Over p P → ArtinGalois.Loc.IsPotentiallyCrystallineAt d2.k P d4.r) ∧
  (∃ Z : Finset (Ideal Zb), ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (d4.r '' (Ine P ⊓ Gal d2.k : Subgroup AbsGaloisRat)).Finite ∧
    ((∀ P₀ ∈ Z, ¬ LieOverSamePlace d2.k P P₀) → RegularReciprocity.St.UnrAt d2.k P d4.r)) ∧
  ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ AutomorphyLiftingStatement.loc d2.k P ≤ Gal d2.k' ∧ AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc d2.k P) d4.r ∧
    ∃ S : Finset (Matrix (Fin d4.f.n) (Fin d4.f.n) (Ql p)), ∀ g ∈ AutomorphyLiftingStatement.loc d2.k P, ∃ s ∈ S, ∃ c : Ql p, (d4.r g).val = c • s
def EllipticIsSupercuspidal : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (e : ℕ) (w : RamanujanSelberg.Pl k), ArtinGalois.Aut.Sph f.φ →
  ArtinGalois.FieldTowers.Elliptic e w f → ArtinGalois.Aut.IsSupercuspidalAt w f.φ
def UnramifiedSatakeCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F) (ρ : Rep p f.n)
  (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ), ArtinGalois.Aut.Belongs ι f ρ → P.IsMaximal → v.asIdeal = P.under (𝓞 F) → SatOf v f.φ a →
  ((p : Zb) ∉ P → RegularReciprocity.St.UnrAt F P ρ ∧ RegularReciprocity.St.MatchAt ι ((f.n : ℤ) - 1) ρ P v a) ∧
  ∀ j : Qb →+* Ql p, (p : Zb) ∈ P → Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ ∃ rw, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) rw 0 ∧
    ∀ γ ∈ localGaloisSubgroup j F P, ∀ m, PadicHodge.Deg γ 0 m → p ^ m = qN F P →
      (rw γ).charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom
def StepHodgeTateWeights : Prop := ∀ (p b κ : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F)
  (ρ : Rep p f.n), f.n = 2 * b + 1 → ArtinGalois.Aut.Polarised f → ArtinGalois.Aut.Step (κ : ℤ) f → ArtinGalois.Aut.Belongs ι f ρ → HasStepHodgeTateWeights F b κ ρ
def EllipticSupercuspidalOfDictionary : Prop := AutomorphicFormsCorrespondence → ArtinGalois.EllipticPrimeRank.E1 → EllipticIsSupercuspidal
def SatakeCompatibilityOfDictionary : Prop := AutomorphicFormsCorrespondence → UnramifiedSatakeCompatibility
def StepHodgeTateOfInfinitesimal : Prop := AutomorphicFormsCorrespondence → StepInf → StepHodgeTateWeights
def LocalPropertiesOfChebotarev : Prop := BaseFieldDataClaims → AutomorphicFormsCorrespondence → RecLoc → UnramifiedSatakeCompatibility → StepHodgeTateWeights → CharactersWithLocalConditions.Chebotarev → PiLoc
def LargeFieldPreliminaryOfData : Prop := Claims → DataExist → PiLoc → ArtinGalois.Lift.LemmaB4_1 → ArtinGalois.Lift.ProjFacts → ArtinGalois.Lift.PropB4_2form → ArtinGalois.Lift.PropB4_2seed → LargeFieldPreliminary
def LargeFieldChoiceOfSlopes : Prop := Claims → PiLoc → SlopesRes → ArtinGalois.Lift.ProjFacts → ArtinGalois.Loc.ApproxFacts → PropB5_3 → LargeFieldPreliminary → LargeFieldChoice
def StepInfinitesimalOfCuspidal : Prop := ToCusp → StepInf
def LocalReciprocityOfDictionary : Prop := AutomorphicFormsCorrespondence → RecLoc
def InducedAutomorphyOfReciprocity : Prop := RegularReciprocity.St.ReciprocityCompatibleEverywhere → StepInf → LemmaB3_1
def R_fld : Prop := BaseFieldDataClaims → DihedralCocycleField
def R_tau : Prop := BaseFieldDataClaims → B12' → B1_1 → AuxiliaryFieldExists → DihedralCocycleField → AnticyclotomicCharacterExists → TauEx
def DihedralAutomorphyOfInduced : Prop := BaseFieldDataClaims → AutomorphicFormsCorrespondence → RecLoc → UnramifiedSatakeCompatibility → LemmaB3_1 → TauEx → LemmaB3_2
def R_gl : Prop := BaseFieldDataClaims → AutomorphicFormsCorrespondence → StepInf → RecLoc → UnitaryBaseChange.UnitaryBaseChangeAscent → UnitaryBaseChange.UnitaryBaseChangeDescent → UnitaryBaseChange.UnitaryBasicFacts → UnitaryBaseChange.ExB → ArtinGalois.UnitaryFormCount.BoundedBaseChangeMultiplicity → ArtinGalois.UnitaryFormCount.DCount → GLCount
def R_low : Prop := BaseFieldDataClaims → AutomorphicFormsCorrespondence → RecLoc → EllipticIsSupercuspidal → UnramifiedSatakeCompatibility → StepHodgeTateWeights → RegularReciprocity.St.ReciprocityCompatibleEverywhere → CharactersWithLocalConditions.Chebotarev → ArtinGalois.EllipticPrimeRank.E1 → BreakUnit → LemmaB3_2 →
  GLCount → FloorFin → ArtinGalois.BEx.TheoremB0_2V
end ArtinGalois.AutomorphyLiftingGlobalData
