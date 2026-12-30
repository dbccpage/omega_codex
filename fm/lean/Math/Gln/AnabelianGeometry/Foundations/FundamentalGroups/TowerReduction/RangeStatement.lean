import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.OfSpecialisationDatum

noncomputable section

namespace PadicSections
namespace G

open B SpecialisationDatum GenusZeroSpecialisation HR

def TowerElementFixedByOpenSubgroup : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : twT k L A l S), ∃ (N : Subgroup (towerGaloisGroup₂ k L A l S)) (d : ℕ),
      IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) ∧ (∀ σ ∈ N, σ x = x) ∧ N.index = d ∧ d ≠ 0 ∧
      ∀ s : Fin (d + 1) → twT k L A l S, (∀ i, ∀ σ ∈ N, σ (s i) = s i) → ¬ LinearIndependent L s

def OpenSubgroupFixedFieldFinite : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (N : Subgroup (towerGaloisGroup₂ k L A l S)) (d : ℕ),
      IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) → N.index = d → d ≠ 0 →
      ∃ s : Fin d → twT k L A l S, (∀ i, ∀ σ ∈ N, σ (s i) = s i) ∧ LinearIndependent L s

def OrbitSumFixedPrimePowerCard : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : twT k L A l S) (N : Subgroup (towerGaloisGroup₂ k L A l S)),
      IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
      ∃ (r b : ℕ) (σ : Fin r → towerGaloisGroup₂ k L A l S), r ∣ l ^ b ∧ (∀ i, σ i ∈ N) ∧
        ∀ τ ∈ N, τ (∑ i, σ i x) = ∑ i, σ i x

def ReducedFixedElementLifts : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (d : ℕ) (x : Fin d → D.w),
      LinearIndependent (RatFunc (ClosureResidueField u)) (fun i => D.j (IsLocalRing.residue D.w (x i))) →
      LinearIndependent (RatFunc (HE.Cl K)) (fun i => (x i : MarkedLineTower l a))

end G
end PadicSections
