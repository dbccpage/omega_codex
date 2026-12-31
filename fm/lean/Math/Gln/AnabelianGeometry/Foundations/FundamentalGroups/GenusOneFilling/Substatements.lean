import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B
open Pointwise

def ProfiniteQuotientIsProfinite : Prop :=
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (N : Subgroup E), N.Normal → IsClosed (N : Set E) →
    ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E')
      (_ : T2Space E') (_ : TotallyDisconnectedSpace E') (q : E →* E'), Continuous q ∧
      Function.Surjective q ∧ q.ker = N

def RestrictionKernelEqStabilizerClosure : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), twBase k L A l →
  ∀ (n m : ℕ) (S : Fin n → HPlace k L) (σ : Fin m → Fin n), Function.Injective S → Function.Injective σ →
  ∀ f : towerGaloisGroup₂ k L A l (Set.range S) →* towerGaloisGroup₂ k L A l (Set.range (S ∘ σ)), (∀ si, FrattiniFrame.IsRes l si (f si)) →
    f.ker = (Subgroup.normalClosure (⋃ (i : Fin n) (_ : i ∉ Set.range σ) (W : towerPlace k L A l (Set.range S))
      (_ : W.1.comap (algebraMap L _) = (S i).1), (twStab W : Set (towerGaloisGroup₂ k L A l (Set.range S))))).topologicalClosure

def FrobeniusRestrictsToSubtower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), twBase k L A l →
  ∀ (n m : ℕ) (S : Fin n → HPlace k L) (σ : Fin m → Fin n), Function.Injective S → Function.Injective σ →
  ∀ (Q : ℕ) (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)), twFrob Q ph → KeepsS l S ph →
  ∃ ph' : twT k L A l (Set.range (S ∘ σ)) ≃+* twT k L A l (Set.range (S ∘ σ)),
    twFrob Q ph' ∧ KeepsS l (S ∘ σ) ph' ∧
    ∀ x : twT k L A l (Set.range (S ∘ σ)), ∃ y : twT k L A l (Set.range S),
      (y : A) = (x : A) ∧ ((ph y : _) : A) = ((ph' x : _) : A)

def IsoDescendsToQuotient : Prop :=
  ∀ (D D' E E' : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [T2Space D']
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
    (F : Subgroup E) (F' : Subgroup E') (al : D ≃ₜ* F) (res : D →* D') (q : E →* E'),
    Continuous res → Function.Surjective res → Continuous q → F.map q = F' →
    res.ker.map (F.subtype.comp al.toMulEquiv.toMonoidHom) = q.ker ⊓ F →
    ∃ al' : D' ≃ₜ* F', ∀ s, ((al' (res s) : F') : E') = q ((al s : F) : E)

def MarkingMapsStabilizerClosure : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), twBase k L A l →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (F : Subgroup E),
    F.Normal → IsClosed (F : Set E) →
  ∀ (n : ℕ) (c : Fin n → F) (S : Fin n → HPlace k L) (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F),
    Function.Injective S → IsInertiaMarking F c l S al →
    (∀ (e : E) (i : Fin n), ∃ f : F, MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map F.subtype) =
      MulAut.conj (f : E) • ((Subgroup.zpowers (c i)).topologicalClosure.map F.subtype)) →
  ∀ I : Finset (Fin n),
    ((Subgroup.normalClosure (⋃ (i : Fin n) (_ : i ∈ I) (W : towerPlace k L A l (Set.range S))
      (_ : W.1.comap (algebraMap L _) = (S i).1), (twStab W : Set (towerGaloisGroup₂ k L A l (Set.range S))))).topologicalClosure).map
      (F.subtype.comp al.toMulEquiv.toMonoidHom) =
    (Subgroup.normalClosure ((fun j => (c j : E)) '' (I : Set (Fin n)))).topologicalClosure

def MarkingDescendsToQuotient : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), twBase k L A l →
  ∀ (E E' : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
    (F : Subgroup E) (F' : Subgroup E') (q : E →* E'), Continuous q → IsClosed (F : Set E) → F.map q = F' →
  ∀ (n m : ℕ) (c : Fin n → F) (c' : Fin m → F') (S : Fin n → HPlace k L) (σ : Fin m → Fin n),
    Function.Injective S → Function.Injective σ → (∀ j, (c' j : E') = q (c (σ j))) →
  ∀ (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) (al' : towerGaloisGroup₂ k L A l (Set.range (S ∘ σ)) ≃ₜ* F')
    (res : towerGaloisGroup₂ k L A l (Set.range S) →* towerGaloisGroup₂ k L A l (Set.range (S ∘ σ))), (∀ si, FrattiniFrame.IsRes l si (res si)) →
    (∀ s, ((al' (res s) : F') : E') = q ((al s : F) : E)) →
    IsInertiaMarking F c l S al → IsInertiaMarking F' c' l (S ∘ σ) al'

end GenusOneFreeBasis
end G
end PadicSections
