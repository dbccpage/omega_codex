import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR
open scoped Pointwise

def LeafA1 : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (e : E) (i : Fin n), ∃ f ∈ π.ker,
      MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype) =
        MulAut.conj f • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)

def DecompositionGroupCompatibility : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ u ∈ PL, ∀ (d : ℕ) (a : Fin n → Option (kF (K := K) p)) (al : MarkedLineGaloisGroup l a ≃ₜ* π.ker)
      (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (e : E), HE.DegIs p u d → PtNorm a →
      (∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) → Mark π.ker c l a al → FixesLineCoordinate l a ph →
      ActsAsPowOnConstants l a (p ^ d) ph → HE.Fr p (π e) u d → Rel π.ker l a ph al e →
      ∀ g : HE.GK K, HE.act g u = u → ∀ gh : MarkedLineTower l a ≃+* MarkedLineTower l a, FixesLineCoordinate l a gh →
        (∀ x y : kF (K := K) p, (y : HE.Cl K) = g x → gh (cM l a x) = cM l a y) →
        ∃ e' : E, π e' = g ∧ ∀ τ τ' : MarkedLineGaloisGroup l a, (∀ x, τ' (gh x) = gh (τ x)) →
          ((al τ' : π.ker) : E) = e' * (al τ : E) * e'⁻¹

def LeafA2Ext : Prop := ∀ (p l n : ℕ) (K : Type) [Field K] (g : HE.GK K)
    (a a' : Fin n → Option (kF (K := K) p)),
    (∀ i, Option.map Subtype.val (a' i) = Option.map (⇑g) (Option.map Subtype.val (a i))) →
    ∃ gh : MarkedLineTower l a ≃+* MarkedLineTower l a', gh (tM l a) = tM l a' ∧
      ∀ x y : kF (K := K) p, (y : HE.Cl K) = g x → gh (cM l a x) = cM l a' y

def DecompositionFixesFiniteFieldConstants : Prop := ∀ (p : ℕ) (K : Type) [Field K] (u : ValuationSubring (HE.Cl K)) (d : ℕ),
    p.Prime → u ≠ ⊤ → HE.DegIs p u d → ∀ g : HE.GK K, HE.act g u = u →
    ∀ x : kF (K := K) p, x ^ (p ^ d) = x → g x = x

def GenusZeroDecompositionAssembly : Prop := LeafA1 → DecompositionGroupCompatibility → LeafA2Ext → DecompositionFixesFiniteFieldConstants → LeafA2

def ClosedMeetsCosetsEqUniv : Prop := ∀ (E Q : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (π : E →* Q), Continuous π → Function.Surjective π → ∀ H : Subgroup E, IsClosed (H : Set E) →
    π.ker ≤ H → (∀ N : Subgroup Q, IsOpen (N : Set Q) → N.Normal → ∀ q : Q, ∃ e ∈ H, q⁻¹ * π e ∈ N) →
    H = ⊤

def KernelConjClassStabilizer : Prop := ∀ (E Q : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (π : E →* Q), Continuous π → ∀ Z : Subgroup π.ker, IsClosed (Z : Set π.ker) →
    ∃ H : Subgroup E, IsClosed (H : Set E) ∧ π.ker ≤ H ∧ ∀ e : E,
      e ∈ H ↔ ∃ f ∈ π.ker, MulAut.conj e • Z.map π.ker.subtype = MulAut.conj f • Z.map π.ker.subtype

def CyclotomicClassStabilizer : Prop := ∀ (E Q : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (π : E →* Q), Continuous π → ∀ (l b : ℕ) (χ : E →* (ZMod (l ^ b))ˣ), Continuous χ →
    (∀ e ∈ π.ker, χ e = 1) → ∀ (N : Subgroup E), N.Normal → IsClosed (N : Set E) → ∀ x ∈ π.ker,
    x ^ (l ^ b) ∈ N → ∃ H : Subgroup E, IsClosed (H : Set E) ∧ π.ker ≤ H ∧ ∀ e : E,
      e ∈ H ↔ ∃ f ∈ π.ker, ∃ y ∈ N, e * x * e⁻¹ = f * x ^ (χ e : ZMod (l ^ b)).val * f⁻¹ * y

def GenusZeroConjugacyClassReduction : Prop := ClosedMeetsCosetsEqUniv → KernelConjClassStabilizer → LeafA1

end FamCut
end G
end PadicSections
