import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W U R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing U] [CommRing R]
  {S : F.Lev} (𝔣 : Frame W n S) (𝔫 : Sh.Num F)

def Central {N} {R : ℕ → Type} [∀ j, CommRing (R j)] (T : 𝔫.Ops N S R) : Prop :=
  ∀ v k, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (T i * Sh.Oper.hecke _ _ v k - Sh.Oper.hecke _ _ v k * T i).Null

def eig (g : 𝕋 (OO W) F n →+* R) : Sh.Eig (n + 1) S R := ⟨𝔣.y.st.map (g.comp 𝔣.x), fun v =>
  if h : Wild v then 0 else ((((uT (OO W) F n).Q ⟨v, h⟩).comp (.X - 1)).reflect (n + 1)).map g⟩

structure Simple (J : Ideal (𝕋 (OO W) F n)) : Prop where
  deep : S.IsDeep
  prime : J.IsPrime
  rel : rel₀ (OO W) n S ≤ J
  noeth : IsNoetherianRing (𝕋 (OO W) F n ⧸ J)
  char : (p : 𝕋 (OO W) F n) ∉ J
  mult : ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] (g : 𝕋 (OO W) F n →+* Λ), IsLocalHom g → RingHom.ker g = J →
    𝔫.MultiplicityLowerBound (eig 𝔣 g) ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ (eig 𝔣 g) ⊥
  scalar : ∀ (k : Type) [Field k] (g : 𝕋 (OO W) F n →+* k), RingHom.ker g = J → ∀ T, Central 𝔫 T → ∃ θ, ∀ d,
    Sh.ActsBy (𝔫.heckePart .univ (𝔣.op (𝔣.ord 𝔫) g) (eig 𝔣 g).hecke d) (𝔣.op (𝔣.ord 𝔫) g T) θ

def IsVal (h : 𝕋 (OO W) F n →+* U) (I : Ideal U) (s : U →+* R) (θ : 𝔣.Ops 𝔫 → R) : Prop :=
  I ≤ RingHom.ker s ∧ ∃ (k : Type) (_ : Field k) (g : U →+* k) (val : _), RingHom.ker g = I ∧ 𝔣.Has (𝔣.ord 𝔫) (g.comp h) val ∧
    ∀ T, Central 𝔫 T → ∃ a c, s c ≠ 0 ∧ g c * val T = g a ∧ s c * θ T = s a

structure IsOpChar [IsLocalRing R] (g : 𝕋 (OO W) F n →+* R) (θ : 𝔣.Ops 𝔫 → R) : Prop where
  add : ∀ T T', Central 𝔫 T → Central 𝔫 T' → θ (T + T') = θ T + θ T'
  mul : ∀ T T', Central 𝔫 T → Central 𝔫 T' → θ (T * T') = θ T * θ T'
  scalar : ∀ a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ), θ (fun i => algebraMap _ _ (a i)) = g (𝔣.x a)
  hecke : ∀ (v : TamePrime F) i, v.1 ∉ S.primes → θ (𝔫.hecke _ S _ v.1 i) = g ((uT _ F n).rev v i)
  cont : ∀ e : ℕ, ∃ l : ℕ, ∀ T, Central 𝔫 T → ArtinAllFields.OperatorCalculus.Htpy (𝔫.sop ⊥ ((Ideal.Quotient.mk
    ((maximalIdeal 𝔣.Λ ^ l).map ((ultraLimitHom 𝔣.Λ).comp (Pi.constRingHom _ _)))).comp (Sh.lim 𝔣.Λ)) 𝔣.y.st T) 0 → θ T ∈ maximalIdeal R ^ e
  occurs : ∀ (k : Type) [Field k] (f : R →+* k) (e : 𝔣.Ops 𝔫 →₀ k), (∀ T ∈ e.support, Central 𝔫 T) →
    Module.End.HasEigenvalue (HomologicalComplex.homologyMap (𝔣.act (𝔣.ord 𝔫) (f.comp g) e) (Sh.top (n + 1) 𝔫.K)).hom (e.sum fun T a => a * f (θ T))

end ArtinAllFields.EF.MC
