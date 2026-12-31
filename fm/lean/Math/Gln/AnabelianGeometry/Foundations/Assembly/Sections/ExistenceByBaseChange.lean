import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Sections.ExistenceOverFixedField

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def SecMuK (l : ℕ) (K : Type) [Field K] : Prop :=
  ∀ z : HE.Cl K, z ^ l = 1 → ∃ x : K, algebraMap K (HE.Cl K) x = z

def SecFil {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* HE.GK K) (c : Fin (n + 1) → π.ker) (fi : π.ker →* MarkedLineGaloisGroup l a) : Prop :=
  Continuous fi ∧ Function.Surjective fi ∧
  fi.ker = (Subgroup.normalClosure ({c (Fin.last n)} : Set π.ker)).topologicalClosure ∧
  (∀ i : Fin n, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ W.1 ∧
    (Subgroup.zpowers (c (Fin.castSucc i))).topologicalClosure.map fi = twStab W) ∧
  ∀ g : HE.GK K, ∃ y : E, π y = g ∧
    (∀ z : π.ker, z ∈ (Subgroup.zpowers (c (Fin.last n))).topologicalClosure ↔
      (⟨y * z * y⁻¹, π.normal_ker.conj_mem z z.2 y⟩ : π.ker) ∈
        (Subgroup.zpowers (c (Fin.last n))).topologicalClosure) ∧
    ∀ (x : π.ker) (t : MarkedLineTower l a),
      fi ⟨y * x * y⁻¹, π.normal_ker.conj_mem x x.2 y⟩ t = s g (fi x ((s g).symm t))

def SecMu (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL,
    SecHyp P p l n ka K a s S₀ PL → SecMuK l K → ∃ W, SecFixBy s Set.univ W

def SectionCyclotomicBaseChange (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop := SecMu P → SecExH P

def SecTow (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) (Q : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL,
    SecHyp P p l n ka K a s S₀ PL → SecMuK l K →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K),
      Continuous π ∧ Function.Surjective π ∧
    ∃ (c : Fin (n + 1) → π.ker) (S : Set (ValuationSubring K)), S.Finite ∧ InertiaInnerOutside π S ∧
    ∃ PL' : Set (ValuationSubring (HE.Cl K)), Q p K S PL' ∧ SecLawFr p l (n + 1) π c PL' ∧
    ∃ fi : π.ker →* MarkedLineGaloisGroup l a, SecFil s π c fi

def SecBack (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL,
    SecHyp P p l n ka K a s S₀ PL → SecMuK l K →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
      [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
    ∀ (c : Fin (n + 1) → π.ker) (fi : π.ker →* MarkedLineGaloisGroup l a), SecFil s π c fi → SecLawOut l (n + 1) π c → ∃ W, SecFixBy s Set.univ W

theorem secMu_of (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) (Q : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop) (hL : SecLawWith Q) (hT : SecTow P Q) (hB : SecBack P) : SecMu P := by
  intro p l n ka K _ _ _ _ _ a s S₀ PL hH hmu
  have hH0 := hH
  obtain ⟨hp, hl, hpl, hn, hK, -⟩ := hH0
  obtain ⟨E, _, _, _, _, _, _, π, hπ, hπs, c, S, hS, hInn, PL', hQ, hFr, fi, hfi⟩ :=
    hT p l n ka K a s S₀ PL hH hmu
  exact hB p l n ka K a s S₀ PL hH hmu E π hπ hπs c fi hfi
    (hL p l (n + 1) hp hl hpl (by omega) ka K hK E π hπ hπs c S hS hInn PL' hQ hFr)

theorem secExH_ofCut (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) (Q : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop) (hL : SecLawWith Q) (hC : SectionCyclotomicBaseChange P) (hT : SecTow P Q)
    (hB : SecBack P) : SecExH P :=
  hC (secMu_of P Q hL hT hB)

end HR
end G
end PadicSections
