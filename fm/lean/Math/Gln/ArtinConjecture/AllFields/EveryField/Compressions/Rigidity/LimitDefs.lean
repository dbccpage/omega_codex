import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

variable (𝔱 n S) in
structure Chr where
  χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ
  st : ∀ i : StageIndex₂, (Af 𝔱.𝔫.K)ˣ →* (TruncatedStageRing (𝔱.fr n S).Λ i.1)ˣ
  cls : ∀ i : StageIndex₂, IsClassFn (𝔱.𝔫.lev S i.2) (st i)
  lim : ∀ j (a : ℕ → (Af 𝔱.𝔫.K)ˣ), ∀ᶠ m in ArtinSoluble.NatHyperfilter, (st (j, m) (a m)).val = algebraMap ℤ_[p] _ (χ (𝔱.𝔫.limCl S a)).val

def Chr.Z (χ : Chr n S 𝔱) (𝔷 : ZetaOperatorFamily 𝔱) (s : Bool) (k : ℕ) : (𝔱.fr n S).Ops 𝔱.𝔫 := fun i =>
  fl s (𝔱.𝔫.katz (R := TruncatedStageRing (𝔱.fr n S).Λ) (n + 1) S (𝔱.𝔫.kr 𝔷.𝒪) S (fun i a => (ArtinAllFields.Cx.eps p .univ (TruncatedStageRing (𝔱.fr n S).Λ i.1) a).val ^ k * (χ.st i a).val) i)

variable (b) in
def onTop (g : 𝕋 (OO W) D.K n →+* R) (T : (𝔱.fr n S).Ops 𝔱.𝔫) : Module.End R (((𝔱.fr n S).cx (𝔱.crit n b S) g).homology (Sh.top (n + 1) 𝔱.𝔫.K)) :=
  (HomologicalComplex.homologyMap ((𝔱.fr n S).op (𝔱.crit n b S) g T) _).hom

variable (𝔱 n S) in
structure Scal where
  m : ∀ i : StageIndex₂, Oper 1 (TruncatedStageRing (𝔱.fr 0 S).Λ i.1) 𝔱.𝔫.X (𝔱.𝔫.lev S i.2) → TruncatedStageRing (𝔱.fr n S).Λ i.1
  g : 𝕋 (OO W) D.K 0 →+* OO (𝔱.fr n S).Λ
  isLocal : IsLocalHom g
  ker : hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g
  has : (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g fun T => Sh.lim _ fun i => m i (T i)

def Scal.IsCharacterScalars (σ : Scal n S 𝔱) (s : Bool) (χ : Chr n S 𝔱) : Prop := ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ φ : TruncatedStageRing (𝔱.fr 0 S).Λ i.1 →ₐ[W] TruncatedStageRing (𝔱.fr n S).Λ i.1,
  ∀ T r, IsSc (move s (χ.st i) (Oper.push T φ.toRingHom (𝔱.𝔫.lev S i.2))) r → σ.m i T = r

def Scal.Times (σ : Scal n S 𝔱) (𝔷 : ZetaOperatorFamily 𝔱) (κ : 𝔷.Kind) (c : MC.ThetaCoefficientIndex D.K) (G : (𝔱.fr n S).Ops 𝔱.𝔫) : Prop := ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
  Conv atTop (fun M : ℕ => ∑ᶠ h : c.S.LevelClassGroup ⧸ c.U.toSubgroup, ∑ a ∈ Finset.Icc (-M : ℤ) M,
    σ.m i (𝔷.op 0 S (κ, ⟨c.S, c.U, c.g / h.out, c.k - a⟩) i) • 𝔷.op n S (κ, ⟨c.S, c.U, h.out, a⟩) i) (G i)

end ArtinAllFields.EF.Rat.CompressionRigidity
