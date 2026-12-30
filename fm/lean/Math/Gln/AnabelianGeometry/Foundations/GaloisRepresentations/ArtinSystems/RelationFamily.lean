import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

namespace PadicSections.G.RelationFamilySystem

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy

variable {E G : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]

def RelationFamilyHypotheses (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (F0 : Subgroup E) (I : Type)
    [Preorder I] (R : I → Set (G × E)) : Prop :=
  (∀ i i' : I, i ≤ i' → R i' ⊆ R i) ∧
  (∀ i, ∀ q ∈ R i, QuotientGroup.mk' F q.2 = d q.1) ∧
  (∀ i, ∀ q ∈ R i, ∀ a : ℕ, 1 ≤ a → (q.1 ^ a, q.2 ^ a) ∈ R i) ∧
  (∀ i, ∀ q ∈ R i, ∀ (s : G) (ga : E), QuotientGroup.mk' F ga = d s →
    (s * q.1 * s⁻¹, ga * q.2 * ga⁻¹) ∈ R i) ∧
  (∀ i, Dense (Prod.fst '' R i)) ∧
  ∀ E' : Subgroup E, IsOpen (E' : Set E) → F ≤ E' → ∀ V : OpenKernelComplexRep E', ∃ i : I,
    ∃ rh : OpenKernelComplexRep (subgroupOverOpenSubgroup F d E'),
      (∀ q ∈ R i, ∀ (hg : q.1 ∈ subgroupOverOpenSubgroup F d E') (he : q.2 ∈ E'),
        tr rh.r ⟨q.1, hg⟩ = tr V.r ⟨q.2, he⟩) ∧
      (NoInv V.r {x : E' | (x : E) ∈ F0} → NoInv rh.r {g : subgroupOverOpenSubgroup F d E' | d g = 1})

end PadicSections.G.RelationFamilySystem

namespace PadicSections.G.GeometricGaloisSubgroup

open PadicSections.G.RepresentationTraceConjugacy HE

def EulerProductHypotheses (p : ℕ) {K L : Type} [Field K] [Field L] (j : Cl L → Cl K) (F0 : Subgroup (GK L))
    (PL : Set (ValuationSubring (Cl K))) (e : ValuationSubring (Cl K) → GK K → Set (GK L)) :
    Prop :=
  (∀ g : GK K, ∃ x : GK L, Lift p j x g) ∧
  (∀ u ∈ PL, ∀ (g : GK K) (n : ℕ), Fr p g u n → (e u g).Nonempty ∧ ∀ x ∈ e u g, Lift p j x g) ∧
  (∀ u ∈ PL, ∀ (g : GK K) (n : ℕ), Fr p g u n → ∀ a : ℕ, 1 ≤ a → ∀ x ∈ e u g,
    x ^ a ∈ e u (g ^ a)) ∧
  (∀ u ∈ PL, ∀ (g : GK K) (n : ℕ), Fr p g u n → ∀ (s : GK K) (ga : GK L), Lift p j ga s →
    ∀ x ∈ e u g, ga * x * ga⁻¹ ∈ e (HE.act s u) (s * g * s⁻¹)) ∧
  ∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ x ∈ E', Lift p j x g}) (V : OpenKernelComplexRep E'), ∃ S : Set (ValuationSubring K), S.Finite ∧ ∃ rh : OpenKernelComplexRep G',
    (∀ u ∈ PL, below u ∉ S → ∀ (g : GK K) (n : ℕ), Fr p g u n → ∀ (hg : g ∈ G'),
      ∀ x ∈ e u g, ∀ (hx : x ∈ E'), tr rh.r ⟨g, hg⟩ = tr V.r ⟨x, hx⟩) ∧
    (NoInv V.r {x : E' | (x : GK L) ∈ F0} → NoInv rh.r {g : G' | (g : GK K) ∈ GeometricGaloisSubgroup₅ K p})

def EMatch (p : ℕ) {K L : Type} [Field K] [Field L] (j : Cl L → Cl K)
    (PL : Set (ValuationSubring (Cl K))) (e : ValuationSubring (Cl K) → GK K → Set (GK L))
    (si : GK K → GK L) : Prop :=
  ∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ x ∈ E', Lift p j x g}) (V : OpenKernelComplexRep E'), ∃ S : Set (ValuationSubring K), S.Finite ∧
    ∀ u ∈ PL, below u ∉ S → ∀ (g : GK K) (n : ℕ), Fr p g u n → ∀ (hg : si g ∈ E'),
      ∀ x ∈ e u g, ∀ (hx : x ∈ E'), tr V.r ⟨si g, hg⟩ = tr V.r ⟨x, hx⟩

end PadicSections.G.GeometricGaloisSubgroup

namespace PadicSections.G

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.RelationFamilySystem PadicSections.G.GeometricGaloisSubgroup HE

def RelationFamilyFromSystem : Prop :=
  ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (F : Subgroup E) [F.Normal],
    IsClosed (F : Set E) → commutator E ≤ F → ∀ d : G →* E ⧸ F, Continuous d →
  ∀ F0 : Subgroup E, F0 ≤ F → IsOpen ((F0.subgroupOf F : Subgroup F) : Set F) → F0.Normal →
  ∀ (I : Type) [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] (R : I → Set (G × E)),
    RelationFamilyHypotheses F d F0 I R →
    ∃ c : G → E, Sys F d c F0 ∧ ∀ E' : Subgroup E, IsOpen (E' : Set E) → F ≤ E' →
      ∀ V : OpenKernelComplexRep E', ∃ i : I, ∀ q ∈ R i, ∀ (hc : c q.1 ∈ E') (he : q.2 ∈ E'),
        tr V.r ⟨c q.1, hc⟩ = tr V.r ⟨q.2, he⟩

def EulerProductRigidity : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L],
    B.IsFunField kb L →
  ∀ j : Cl L → Cl K, ConstIso p j →
  ∀ F0 : Subgroup (GK L), F0 ≤ GeometricGaloisSubgroup₅ L p →
    IsOpen ((F0.subgroupOf (GeometricGaloisSubgroup₅ L p) : Subgroup (GeometricGaloisSubgroup₅ L p)) : Set (GeometricGaloisSubgroup₅ L p)) → F0.Normal →
  ∀ PL : Set (ValuationSubring (Cl K)), HR.IsDensePlaceSet (K := K) p PL →
  ∀ e : ValuationSubring (Cl K) → GK K → Set (GK L), EulerProductHypotheses p j F0 PL e →
  ∃ (pi : Cl L →+* Cl K) (si : GK K →* GK L), Continuous si ∧ IsOpen (Set.range si) ∧
    (∀ g x, pi (si g x) = g (pi x)) ∧ (∀ g, Lift p j (si g) g) ∧ EMatch p j PL e si ∧
    ∀ si' : GK K →* GK L, Continuous si' → (∀ g, Lift p j (si' g) g) → EMatch p j PL e si' →
      ∃ f ∈ GeometricGaloisSubgroup₅ L p, ∀ g, si' g = f * si g * f⁻¹

def EulerProductRigidityConverse : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L],
    B.IsFunField kb L →
  ∀ j : Cl L → Cl K, ConstIso p j → ∀ si : GK K →* GK L, Continuous si →
    IsOpen (Set.range si) → (∀ g, Lift p j (si g) g) →
  ∀ PL : Set (ValuationSubring (Cl K)), HR.IsDensePlaceSet (K := K) p PL →
    EulerProductHypotheses p j (GeometricGaloisSubgroup₅ L p ⊓ Subgroup.normalCore si.range) PL (fun _ g => {x | IsConjBySubgroup (GeometricGaloisSubgroup₅ L p) (si g) x})

end PadicSections.G
