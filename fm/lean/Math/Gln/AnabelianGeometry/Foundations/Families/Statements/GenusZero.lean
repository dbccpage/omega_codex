import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroDatum

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR
open scoped Pointwise

section Cl

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E]

def LocalMarkingIsFrobeniusDatum (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))
    (aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker) : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ PtNorm (aK u) ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (aK u i) = aK u i) ∧ Mark π.ker c l (aK u) (al u) ∧
    ∃ ph : MarkedLineTower l (aK u) ≃+* MarkedLineTower l (aK u), FixesLineCoordinate l (aK u) ph ∧ ActsAsPowOnConstants l (aK u) (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ Rel π.ker l (aK u) ph (al u) e

def PointsEquivariant (PL : Set (ValuationSubring (HE.Cl K)))
    (aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p)) : Prop :=
  ∀ (g : HE.GK K) u, u ∈ PL → ∀ i,
    Option.map Subtype.val (aK (HE.act g u) i) = Option.map (⇑g) (Option.map Subtype.val (aK u i))

def MarkingsEquivariant (π : E →* HE.GK K) (PL : Set (ValuationSubring (HE.Cl K)))
    (aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker) : Prop :=
  ∀ (g : HE.GK K) u, u ∈ PL → ∀ gh : MarkedLineTower l (aK u) ≃+* MarkedLineTower l (aK (HE.act g u)),
    gh (tM l _) = tM l _ → (∀ x y : kF (K := K) p, (y : HE.Cl K) = g x → gh (cM l _ x) = cM l _ y) →
    ∃ e : E, π e = g ∧ ∀ τ τ', (∀ x, τ' (gh x) = gh (τ x)) →
      ((al (HE.act g u) τ' : π.ker) : E) = e * (al u τ : E) * e⁻¹

def ZeP (π : E →* HE.GK K) (c : Fin n → π.ker)
    (aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker) (h0 : 0 < n) (b : ℕ) (u : ValuationSubring (HE.Cl K))
    (z : kF (K := K) p) : Prop :=
  ∀ y : MarkedLineTower l (aK u), y ^ (l ^ b) = tM l (aK u) → ((al u).symm (c ⟨0, h0⟩)) y = cM l (aK u) z * y

end Cl

def LeafA2 : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∃ (aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker),
      LocalMarkingIsFrobeniusDatum (p := p) (l := l) π c PL aK al ∧ PointsEquivariant PL aK ∧ MarkingsEquivariant (l := l) π PL aK al

def InnerModFrattiniIsSubgroup : Prop := ∀ (l : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (m b : ℕ), ∃ H : Subgroup (HE.GK K), ∀ g : HE.GK K,
    g ∈ H ↔ (∀ z : HE.Cl K, z ^ (l ^ b) = 1 → g z = z) ∧
      ∃ e : E, π e = g ∧ ∃ f ∈ π.ker, ∀ x ∈ π.ker, (e * x * e⁻¹)⁻¹ * (f * x * f⁻¹) ∈ frattiniSeries l π.ker m

def LocalPrimitiveRootExists : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker),
      LocalMarkingIsFrobeniusDatum (p := p) (l := l) π c PL aK al → PointsEquivariant PL aK → MarkingsEquivariant (l := l) π PL aK al →
      ∀ (h0 : 0 < n) (b : ℕ) u, 1 ≤ b → u ∈ PL →
        ∃ z : kF (K := K) p, IsPrimitiveRoot (z : HE.Cl K) (l ^ b) ∧ ZeP π c aK al h0 b u z

def LocalPrimitiveRootInvariant : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker),
      LocalMarkingIsFrobeniusDatum (p := p) (l := l) π c PL aK al → PointsEquivariant PL aK → MarkingsEquivariant (l := l) π PL aK al →
      ∀ (h0 : 0 < n) (b : ℕ) u (g : HE.GK K), 1 ≤ b → u ∈ PL → ∀ z z' : kF (K := K) p,
        ZeP π c aK al h0 b u z → ZeP π c aK al h0 b (HE.act g u) z' → z' = z


end FamCut
end G
end PadicSections
