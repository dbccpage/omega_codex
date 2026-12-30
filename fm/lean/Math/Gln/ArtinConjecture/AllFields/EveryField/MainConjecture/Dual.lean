import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.RankOne
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open LocalAtP
variable {p n : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R]
  {D : Setting p} {A : D.Cls} {X : Set (WildPrime D.K)} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔭 : Ideal (PlainUniversalRing (OO W) D Empty n)} {𝔨 : GlobalChoices₂ D.B} {𝔫 : Sh.Num D.K}
  (𝔬 : FieldChoices 𝔨 𝔫) {S : D.K.Lev} {𝔣 : Frame W n S}

namespace FieldChoices
variable [IsCNL R] [PComplete p R] [Algebra (OO W) R]

theorem rank_one_dual [IsDomain R] {𝔣 : Frame W 0 S} {g : 𝕋 (OO W) D.K 0 →ₐ[OO W] R} [IsLocalHom g] {θ Θ} (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g.toRingHom θ)
    (h : 𝔬.patchedTheta.dual.IsSys 𝔣 θ Θ) {χ : D.K.G →* Rˣ} (has : S.Has χ) (e : ∀ v ∉ S.primes, ((eig 𝔣 g.toRingHom).hecke v).coeff 1 = -χ (frob v))
    {c : ThetaCoefficientIndex D.K} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (t : c.Terms c') :
    c.of (fun T => tw (T.desc χ) (Θ T)) = algebraMap _ R (ultraLimitHom W fun i => (c' i.2).of (𝔬.one W)) := OperatorDuality.rank_one 𝔬 dp v h has e l t

theorem main_dual [Ints p W] [Fits p W] (inp : Inputs) (hn : 0 < n) (y : IsBase A 𝔶) (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (l : Lifts 𝔶 𝔭)
    (w : HasWitness 𝔭) (sum : HasSum A 𝔭) : ∀ᶠ S in high A, ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R]
    (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) (P : PlainUniversalRing (OO W) D Empty n →ₐ[OO W] R) Θ, IsLocalHom s → IsLocalHom P → parallelLocus 0 𝔭 {} S ≤ RingHom.ker P →
    s.comp (plainToLadder (OO W) D n) = P.comp (toK (OO W) D Empty n) → 𝔬.patchedTheta.dual.IsSheetEigenvalueAt 𝔶 S s Θ → ∀ T ≥ 𝔬.X ⊔ S,
    Sim (tameKer 𝔬.X.set S.set T) (Θ T) (Xi D.B 𝔨.s ((const W R).comp Ints.unr) (dualRep (solRep s)) T) := OperatorDuality.main 𝔬 inp hn y h hX l w sum
end FieldChoices

end ArtinAllFields.EF.MC
