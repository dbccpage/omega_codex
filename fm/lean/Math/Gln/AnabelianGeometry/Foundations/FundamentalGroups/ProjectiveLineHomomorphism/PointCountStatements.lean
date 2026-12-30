import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.Statement

noncomputable section

namespace PadicSections
namespace G

variable (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']

def InertialPairFiberFiniteAtPrime : Prop :=
  LocalFieldExtensionStatement → 
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → (∀ _ : Fact l.Prime, ArtinSchreierFamilyAtPrimes l p) →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ w, (InertialPairPointsOver p th w).Finite

def UnramifiedDegreeLeFiberCardAddOneAtPrime : Prop :=
  UnpairedPointSubsingleton → InertialPairFiberFiniteAtPrime → InertialPairUniqueUpToInertia → InertialPairEquivariant → WeakChebotarevFunctionField → LocalFieldExtensionStatement → 
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → (∀ _ : Fact l.Prime, ArtinSchreierFamilyAtPrimes l p) →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ L₁, IsGeometricImageFixedExtension p th L₁ → ∀ w : ValuationSubring (HE.kz (F := ZMod p) p),
    w ≠ ⊤ → (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))), W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w →
      ∀ g, HE.InertAt g W → ∀ x ∈ L₁, g x = x) →
    (HE.kz p).relfinrank L₁ ≤ (InertialPairPointsOver p th w).ncard + 1

end G
end PadicSections
