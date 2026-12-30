import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def RedEq {K : Type} [Field K] (p : ℕ) (u : ValuationSubring (HE.Cl K)) (x : Option (HE.Cl K))
    (y : Option (HR.kF (K := K) p)) : Prop :=
  match x, y with
  | some x, some y => u.valuation (x - (y : HE.Cl K)) < 1
  | some x, none => 1 < u.valuation x
  | none, some _ => False
  | none, none => True

def ProEllQuotientConclusion {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K)) : Prop :=
  ∃ be : π.ker →* HR.MarkedLineGaloisGroup l a, Continuous be ∧ Function.Surjective be ∧
    be.ker = ⨅ (N : Subgroup π.ker) (_ : IsOpen (N : Set π.ker)) (_ : N.Normal)
      (_ : ∃ m : ℕ, N.index = l ^ m), N ∧
    (∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 ∧
      (Subgroup.zpowers (c i)).topologicalClosure.map be = twStab W) ∧
    ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a), HR.FixesLineCoordinate l a gh →
      (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
      ∃ e : E, π e = g ∧ ∀ f : π.ker,
        twIsConj gh (be f) (be ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩)

def Dat {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) : Prop :=
  HE.DegIs p u d ∧ HR.PtNorm b ∧ (∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) ∧
  ∃ al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker, MarkP π.ker c p b al ∧
    ∃ ph : PrimeToPTowerField p b ≃+* PrimeToPTowerField p b, PrimeToCharFixesCoordinate p b ph ∧ PrimeToCharPowerOnConstants p b (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ IntertwinesConjugationPrimeToP π.ker p b ph al e

def Pts {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))
    (a : Fin n → Option (HE.Cl K)) : Prop :=
  HR.PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
    ∃ T : Set (ValuationSubring K), T.Finite ∧ ∀ u ∈ PL, HE.below u ∉ T →
      ∀ (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p)), Dat p π c u d b →
        ∃ σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p, ∀ i, RedEq p u (a i) ((b i).map σ)

def GenusZeroPrimeToPStatement : Prop :=
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S) → HR.IsDensePlaceSet p PL →
  (∀ u ∈ PL, ∃ d b, Dat p π c u d b) →
  ∃ a, Pts p π c PL a ∧ ∀ l : ℕ, l.Prime → l ≠ p → ProEllQuotientConclusion π c l a

def closurePlacesOffSet {K : Type} [Field K] (S : Set (ValuationSubring K)) : Set (ValuationSubring (HE.Cl K)) :=
  {u | u ≠ ⊤ ∧ HE.below u ∉ S}

def CofWith (C : ∀ (p : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (n : ℕ), (Fin n → π.ker) →
    Set (ValuationSubring K) → Prop) : Prop :=
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
  (∀ u ∈ closurePlacesOffSet S, ∃ d b, Dat p π c u d b) → C p K E π n c S

def GenusZeroPrimeToPCofinite : Prop :=
  CofWith fun p K _ E _ _ _ π n c S => ∃ a, Pts p π c (closurePlacesOffSet S) a ∧ ∀ l : ℕ, l.Prime → l ≠ p → ProEllQuotientConclusion π c l a

def GenusZeroPrimeToPCofinitePoints : Prop :=
  CofWith fun p K _ E _ _ _ π n c S => ∃ a, Pts p π c (closurePlacesOffSet S) a

def DenOff : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite → HR.IsDensePlaceSet p (closurePlacesOffSet S)

theorem genusZeroPrimeToPCofinite_of_core (h : GenusZeroPrimeToPStatement) (hD : DenOff) : GenusZeroPrimeToPCofinite := by
  intro p n hp hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu
  exact h p n hp hn ka K hK E π hπ hπs c S hS hInn (closurePlacesOffSet S) (fun u hu => hu.2)
    (hD p hp ka K hK S hS) hu

end GenusZeroPrimeToP
end G
end PadicSections
