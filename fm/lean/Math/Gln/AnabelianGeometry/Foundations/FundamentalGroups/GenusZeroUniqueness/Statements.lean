import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroUniqueness

open B

def IsGenusZeroSolution {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker) : Prop :=
  HR.PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧ HR.Mark π.ker c l a al ∧
  ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a), HR.FixesLineCoordinate l a gh →
    (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) → ∃ e : E, π e = g ∧ HR.Rel π.ker l a gh al e

theorem law0Core_sol (h : HR.Law0Core) : ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
    ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
      [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
    ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
    ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S) → HR.IsDensePlaceSet p PL →
    (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ a : Fin n → Option (HR.kF (K := K) p), HR.PtNorm a ∧
      (∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) ∧
      ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker, HR.Mark π.ker c l a al ∧
      ∃ ph : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a ph ∧ HR.ActsAsPowOnConstants l a (p ^ d) ph ∧
      ∃ e : E, HE.Fr p (π e) u d ∧ HR.Rel π.ker l a ph al e) →
    ∃ a : Fin n → Option (HE.Cl K), ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker, IsGenusZeroSolution π c l a al := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hc hs c S hS hI PL hPL hD hU
  obtain ⟨a, ha, hg, al, hm, hr⟩ := h p l n hp hl hpl hn ka K hK E π hc hs c S hS hI PL hPL hD hU
  exact ⟨a, al, ha, hg, hm, hr⟩

def GenusZeroPointsUnique : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
    ∃ e : ℕ, (∀ i, a' i = Option.map (fun x => x ^ (p ^ e)) (a i)) ∨
      (∀ i, a i = Option.map (fun x => x ^ (p ^ e)) (a' i))

def GaloisLiftsToTower₂ : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)),
    (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) → ∀ g : HE.GK K,
    ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧ ∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)

def CompatibleLiftUnique : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
  ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a), HR.FixesLineCoordinate l a gh →
    (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
    ∃ gh' : HR.MarkedLineTower l a' ≃+* HR.MarkedLineTower l a', HR.FixesLineCoordinate l a' gh' ∧
      (∀ x : HE.Cl K, gh' (HR.cM l a' x) = HR.cM l a' (g x)) ∧
      (∀ σ σ', twIsConj gh σ σ' → twIsConj gh' (al'.symm (al σ)) (al'.symm (al σ'))) ∧
      ∀ gh'' : HR.MarkedLineTower l a' ≃+* HR.MarkedLineTower l a', HR.FixesLineCoordinate l a' gh'' →
        (∀ x : HE.Cl K, gh'' (HR.cM l a' x) = HR.cM l a' (g x)) →
        (∀ σ σ', twIsConj gh σ σ' → twIsConj gh'' (al'.symm (al σ)) (al'.symm (al σ'))) → gh'' = gh'

def StabilizerPlacesCorrespond : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
  ∀ m : Fin n, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a), twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a m) V} _ W.1 ∧
    ∃ W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a'), twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a' m) V} _ W'.1 ∧
    (twStab W).map (al.trans al'.symm).toMulEquiv.toMonoidHom = twStab W' ∧
    ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (gh' : HR.MarkedLineTower l a' ≃+* HR.MarkedLineTower l a'),
      HR.FixesLineCoordinate l a gh → (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
      HR.FixesLineCoordinate l a' gh' → (∀ x : HE.Cl K, gh' (HR.cM l a' x) = HR.cM l a' (g x)) →
      (∀ σ σ', twIsConj gh σ σ' → twIsConj gh' (al'.symm (al σ)) (al'.symm (al σ'))) →
      (∀ x, gh x ∈ W.1 ↔ x ∈ W.1) → ∀ x, gh' x ∈ W'.1 ↔ x ∈ W'.1

def KummerCharactersPowerRelation : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
  ∀ c₀ : ℕ, ∃ la : ℕ, Nat.Coprime la l ∧ ∀ (i : Fin n) (ai ai' : HE.Cl K), a i = some ai → a' i = some ai' →
    ∀ (y : HR.MarkedLineTower l a) (y' : HR.MarkedLineTower l a'), y ^ (l ^ c₀) = HR.tM l a - HR.cM l a ai →
      y' ^ (l ^ c₀) = HR.tM l a' - HR.cM l a' ai' → ∀ (σ : HR.MarkedLineGaloisGroup l a) (ζ : HE.Cl K),
      σ y = HR.cM l a ζ * y → (al'.symm (al σ)) y' = HR.cM l a' (ζ ^ la) * y'

def CrossRatioKummerRelation : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
  ∀ (c₀ la : ℕ), (∀ (i : Fin n) (ai ai' : HE.Cl K), a i = some ai → a' i = some ai' →
    ∀ (y : HR.MarkedLineTower l a) (y' : HR.MarkedLineTower l a'), y ^ (l ^ c₀) = HR.tM l a - HR.cM l a ai →
      y' ^ (l ^ c₀) = HR.tM l a' - HR.cM l a' ai' → ∀ (σ : HR.MarkedLineGaloisGroup l a) (ζ : HE.Cl K),
      σ y = HR.cM l a ζ * y → (al'.symm (al σ)) y' = HR.cM l a' (ζ ^ la) * y') →
  ∀ (i m m' : Fin n) (ai am am' ai' am_ am'_ : HE.Cl K), i ≠ m → i ≠ m' → m ≠ m' →
    a i = some ai → a m = some am → a m' = some am' →
    a' i = some ai' → a' m = some am_ → a' m' = some am'_ →
    ∀ (g : HE.GK K), (∀ z ∈ HE.kSet (K := K) p, g z = z) → ∀ r r' : HE.Cl K,
      r ^ (l ^ c₀) = (am - ai) / (am' - ai) → r' ^ (l ^ c₀) = (am_ - ai') / (am'_ - ai') →
      g r' * r ^ la = r' * (g r) ^ la

def DivisorsCongruentModPowers : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F], p.Prime →
    B.IsFunField k F → ∀ l : ℕ, l.Prime → l ≠ p → ∀ (Pr : Set (F × F)), (∀ z ∈ Pr, z.1 ≠ 0 ∧ z.2 ≠ 0) →
    ∀ la : ℕ → ℕ, (∀ c₀, Nat.Coprime (la c₀) l) →
    (∀ z ∈ Pr, ∀ (v : HPlace k F) (c₀ : ℕ), ∃ γ : v.1.ValueGroup, γ ≠ 0 ∧
      v.1.valuation z.2 = v.1.valuation z.1 ^ la c₀ * γ ^ (l ^ c₀)) →
    ((∃ z ∈ Pr, z.1 ∉ Set.range (algebraMap k F)) → ∃ m m₁ : ℤ, m ≠ 0 ∧ m₁ ≠ 0 ∧ IsCoprime m m₁ ∧
      ∀ z ∈ Pr, ∀ v : HPlace k F, v.1.valuation z.2 ^ m₁ = v.1.valuation z.1 ^ m) ∧
    ∀ x x' : F, (x, x') ∈ Pr → (1 - x, 1 - x') ∈ Pr → x ∉ Set.range (algebraMap k F) →
      ∃ e : ℕ, x' = x ^ (p ^ e) ∨ x = x' ^ (p ^ e)

def UniqueOfNonconstantPoint : Prop :=
  KummerCharactersPowerRelation → CrossRatioKummerRelation → DivisorsCongruentModPowers →
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
  (∃ (j : Fin n) (aj : HE.Cl K), a j = some aj ∧ aj ∉ HR.kF (K := K) p) →
    ∃ e : ℕ, (∀ i, a' i = Option.map (fun x => x ^ (p ^ e)) (a i)) ∨
      (∀ i, a i = Option.map (fun x => x ^ (p ^ e)) (a' i))

def UniqueOfConstantPoints : Prop :=
  GaloisLiftsToTower₂ → CompatibleLiftUnique → StabilizerPlacesCorrespond →
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
  (∀ (j : Fin n) (aj : HE.Cl K), a j = some aj → aj ∈ HR.kF (K := K) p) →
    ∃ e : ℕ, (∀ i, a' i = Option.map (fun x => x ^ (p ^ e)) (a i)) ∨
      (∀ i, a i = Option.map (fun x => x ^ (p ^ e)) (a' i))

theorem genusZeroPointsUnique_of (h1a : GaloisLiftsToTower₂) (h1b : CompatibleLiftUnique) (h1d : StabilizerPlacesCorrespond) (h2 : KummerCharactersPowerRelation) (h3 : CrossRatioKummerRelation)
    (h4 : DivisorsCongruentModPowers) (h5a : UniqueOfNonconstantPoint) (h5b : UniqueOfConstantPoints) : GenusZeroPointsUnique := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ π c a a' al al' hs hs'
  by_cases hc : ∃ (j : Fin n) (aj : HE.Cl K), a j = some aj ∧ aj ∉ HR.kF (K := K) p
  · exact h5a h2 h3 h4 p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' hc
  · push Not at hc
    exact h5b h1a h1b h1d p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' hc

end GenusZeroUniqueness
end G
end PadicSections
