import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.ProfiniteIdempotent
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteExponent.DegreeResidues
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.OneClass
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

def OpenNormalSubgroupsSeparate : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (x : G), (∀ N : Subgroup G, IsOpenNormalSubgroup N → x ∈ N) → x = 1

def ProfinitePowersCommute : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (x y y' : G) (a b : ProfiniteInteger), IsProfinitePow x a y → IsProfinitePow x b y' →
    Commute y y'

def ProfinitePowerUnique : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (x y y' : G) (a : ProfiniteInteger), IsProfinitePow x a y → IsProfinitePow x a y' → y = y'

def PrimaryPartsOfCommutingProduct : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (r l : ℕ) (hr : r.Prime) (hl : l.Prime), r ≠ l → ∀ a b : G, Commute a b → IsProRElement r a →
    IsProRElement l b → IsProfinitePow (a * b) (ProfiniteIntIdempotent.eR hr) a ∧ IsProfinitePow (a * b) (ProfiniteIntIdempotent.eR hl) b

def PrimaryPartCommutesOfConjPow : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (r l : ℕ) (hr : r.Prime), l.Prime → r ≠ l →
    ∀ (ph ta y : G) (q : ℕ), ph * ta * ph⁻¹ = ta ^ q → q ≡ 1 [MOD (if l = 2 then 4 else l)] →
      IsProRElement l ta → IsProfinitePow ph (ProfiniteIntIdempotent.eR hr) y → Commute y ta

def ConjPowOnCyclicClosure : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (ph ta ta' : G) (k : ℕ), ph * ta' * ph⁻¹ = ta' ^ k →
    ta ∈ closure (Subgroup.zpowers ta' : Set G) → ph * ta * ph⁻¹ = ta ^ k

def ProROfOpenNormal : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (r : ℕ) (z : G), IsProRElement r z → ∀ N : Subgroup G, IsOpen (N : Set G) → ∃ k : ℕ, z ^ (r ^ k) ∈ N

def TotallyDisconnectedGroupT2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G], T2Space G

def InertiaFixesConstants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g : HE.GK K)
    (s : ValuationSubring (HE.Cl K)), HE.InertAt g s → ∀ c ∈ HE.kSet (K := K) p, g c = c

def FrobeniusDegreeOnConstants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g : HE.GK K)
    (s : ValuationSubring (HE.Cl K)) (n : ℕ), HE.Fr p g s n →
    (∀ c ∈ HE.kSet (K := K) p, g c = c ^ (p ^ n)) ∧ HE.CDegIs p g (ProfiniteInteger.ofNat n)

def FixedPrimitiveRootCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (L : ℕ) (z : HE.Cl K),
    Nat.Coprime p L → IsPrimitiveRoot z L →
    z ∈ HE.kSet (K := K) p ∧ ∀ n : ℕ, z ^ (p ^ n) = z → p ^ n ≡ 1 [MOD L]

def InertialAtTopTrivial : Prop :=
  ∀ (E : Type) [Field E] (g : HE.GK E), HE.InertAt g ⊤ → g = 1

def LevelZeroGroupEqFixing : Prop :=
  ∀ (K : Type) [Field K] (l : ℕ) (D : HE.Datum K) (m : ℕ),
    HE.GLa l D m 0 = (D.Km m).fixingSubgroup

end G
end PadicSections

end
