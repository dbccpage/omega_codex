import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsAtStage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.EF ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.Cx (part princ IsClassFn IsChar)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]

def stageIdealGenerators (C : Ctx F W) {𝔯 : Rings p W} (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) {r : ℕ} (uS : StageIndex₂ → Fin (r + 1) → C.D.Kˣ) (i : StageIndex₂) :
    Option (Fin r) → 𝔯.R i.1
  | none => (p : 𝔯.R i.1)
  | some b => ((C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) (princ (uS i b.succ))) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1

abbrev stageCongruenceIdeal (C : Ctx F W) {𝔯 : Rings p W} (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) {r : ℕ} (us : ℕ → Fin (r + 1) → C.D.Kˣ) (i : StageIndex₂) :
    Ideal (𝔯.R i.1) :=
  Ideal.span (Set.range (stageIdealGenerators C y (fun i => us i.2) i))

structure StageUnitBasis (C : Ctx F W) {𝔯 : Rings p W} (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (a : C.S.H) where
  q : ℕ
  r : ℕ
  u : Fin r → C.S.U
  a₀ : Fin r
  us : ℕ → Fin (r + 1) → C.D.Kˣ
  τs : ℕ → Fin (r + 1) → ArtinAllFields.Zeta.Chr q C.D.K
  ψs : ℕ → Fin (r + 1) → ArtinAllFields.Zeta.Chr p C.D.K
  ησ : ClassGroupModTorsion C.S →* Multiplicative (ZMod p)
  ηa : ClassGroupModTorsion C.S →* Multiplicative (ZMod p)
  q_ne : q ≠ 0
  root : ∃ σ : C.D.K, IsPrimitiveRoot σ q
  ua : u a₀ = a
  hησ : ∀ g, (ησ (toG C.S g)).toAdd = F.σ g
  hηa : ∀ g, (ηa (toG C.S g)).toAdd = C.S.kummerClass a g
  gens : ∀ b : Fin r, 𝔯.x (fun i => stageIdealGenerators C y (fun i => us i.2) i (some b)) = 𝔯.x (y.δ (.last n) (u b) : StageRingProduct 𝔯.R) - 1
  basis : ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ), ArtinAllFields.Zeta.IsBasis (C.D.lev C.S k) (us k) 0 (τs k) (ψs k)
  kummerSigma : ∀ b : ℕ → (ArtinSoluble.Z.K.Af C.D.K)ˣ, ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ),
    (ψs k 0 (b k)).toAdd = (ησ (ClassGroupModTorsion.mk C.S (C.D.limCl C.S b))).toAdd
  kummerSucc : ∀ b : ℕ → (ArtinSoluble.Z.K.Af C.D.K)ˣ, ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ),
    (ψs k a₀.succ (b k)).toAdd = (ηa (ClassGroupModTorsion.mk C.S (C.D.limCl C.S b))).toAdd
  root1 : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) (princ (us i.2 0))) = 1
  limitIsUnitBasis : C.S.IsUBasis (fun b => C.D.lim C.S (fun m => princ (us m b)))

structure StageCharacters (C : Ctx F W) {𝔯 : Rings p W} (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) {a : C.S.H} (D : StageUnitBasis C y a) where
  χS : ∀ i : StageIndex₂, (ArtinSoluble.Z.K.Af C.D.K)ˣ →* (𝔯.R i.1)ˣ
  cls : ∀ i, IsClassFn (C.D.lev C.S i.2) (χS i)
  inv : C.D.Approx 𝔯.x (derivativeLetter C.S (lastChr (y.map 𝔯.x)) 1 ∘ ClassGroupModTorsion.mk C.S) (fun i z => ((χS i z⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1))
  mdl : ∀ T : F.Lev, IsDeepModulus C.S T →
    IsLetter (fun g : ClassGroupModTorsion T => ((lastChr (y.map 𝔯.x) g.out : 𝔯.Λˣ) : 𝔯.Λ)) ∧
    C.D.Approx 𝔯.x (fun g : T.LevelClassGroup => ((lastChr (y.map 𝔯.x) (ClassGroupModTorsion.mk T g).out : 𝔯.Λˣ) : 𝔯.Λ))
      (fun i z => ((χS i z : (𝔯.R i.1)ˣ) : 𝔯.R i.1))
  ord : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ∃ e, C.D.stageCharacter₂ y i (.last n) ^ p ^ e = 1 ∧ χS i ^ p ^ e = 1
  cong : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ∀ z, ((C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) z) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) -
    ((χS i (part (C.D.lev C.S i.2) z) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) ∈ stageCongruenceIdeal C y D.us i

end ArtinAllFieldsProofs.StageLimitDictionary
