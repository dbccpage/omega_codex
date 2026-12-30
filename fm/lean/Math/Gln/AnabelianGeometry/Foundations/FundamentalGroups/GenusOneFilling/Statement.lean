import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.ConjugacyClassStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B

def CuspFillingKeepsHypotheses : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)),
    GenusOneLawHypotheses p l n ka K E π c S₀ →
    ∀ I : Finset (Fin n), I ≠ Finset.univ →
    ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E')
      (_ : T2Space E') (_ : TotallyDisconnectedSpace E') (q : E →* E'), Continuous q ∧
      Function.Surjective q ∧
      q.ker = (Subgroup.normalClosure ((fun j => (c j : E)) '' (I : Set (Fin n)))).topologicalClosure ∧
      ∃ (π' : E' →* HE.GK K), π'.comp q = π ∧
      ∃ (m : ℕ) (σ : Fin m → Fin n), StrictMono σ ∧ Set.range σ = (↑I : Set (Fin n))ᶜ ∧
      ∃ c' : Fin m → π'.ker, (∀ k, (c' k : E') = q (c (σ k))) ∧ GenusOneLawHypotheses p l m ka K E' π' c' S₀ ∧
      ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, ∀ (d : ℕ) (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
        (S : Fin n → HPlace (kF (K := K) p) L) (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
        (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E),
        GenusOneLevelSubgroup.GenusOneDatumAtPlace p l π c u d S al ph e →
        ∃ (al' : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range (S ∘ σ)) ≃ₜ* π'.ker)
          (ph' : twT (kF (K := K) p) L A l (Set.range (S ∘ σ)) ≃+* twT (kF (K := K) p) L A l (Set.range (S ∘ σ))),
          GenusOneLevelSubgroup.GenusOneDatumAtPlace p l π' c' u d (S ∘ σ) al' ph' (q e) ∧
          (∀ x : twT (kF (K := K) p) L A l (Set.range (S ∘ σ)), ∃ y : twT (kF (K := K) p) L A l (Set.range S), (y : A) = (x : A) ∧ ((ph y : _) : A) = ((ph' x : _) : A)) ∧
          ∀ (s : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S)) (s' : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range (S ∘ σ))),
            (∀ x : twT (kF (K := K) p) L A l (Set.range (S ∘ σ)), ∃ y : twT (kF (K := K) p) L A l (Set.range S), (y : A) = (x : A) ∧ ((s y : _) : A) = ((s' x : _) : A)) →
            ((al' s' : π'.ker) : E') = q ((al s : π.ker) : E)

end GenusOneFreeBasis
end G
end PadicSections
