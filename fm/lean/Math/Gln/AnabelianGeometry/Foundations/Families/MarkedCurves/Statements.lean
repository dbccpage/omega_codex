import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDatumAction

open B HR
open scoped Pointwise

structure Dat (p l n g : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) where
  d : ℕ
  L : Type
  A : Type
  [fL : Field L]
  [fA : Field A]
  [aL : Algebra (kF (K := K) p) L]
  [aA : Algebra L A]
  S : Fin n → HPlace (kF (K := K) p) L
  hC : IsHyperbolicCurveData (kF (K := K) p) L A g S
  al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker
  hM : IsInertiaMarking π.ker c l S al
  ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)
  hF : twFrob (p ^ d) ph
  hK : KeepsS l S ph
  e : E
  hFr : HE.Fr p (π e) u d
  hR : MarkingIntertwinesConj π.ker l S ph al e
  hD : HE.DegIs p u d

attribute [instance] Dat.fL Dat.fA Dat.aL Dat.aA

variable {p l n g : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker} {u : ValuationSubring (HE.Cl K)}

def IsDecompositionActionOnCurve (D : Dat p l n g π c u) (tr : ∀ h : HE.GK K, HE.act h u = u → D.L ≃+* D.L) : Prop :=
  (∀ h h' (hh : HE.act h u = u) (hh' : HE.act h' u = u) (hm : HE.act (h * h') u = u) x,
      tr (h * h') hm x = tr h hh (tr h' hh' x)) ∧
  (∀ h hh (x y : kF (K := K) p), (y : HE.Cl K) = h x →
      tr h hh (algebraMap _ _ x) = algebraMap _ _ y) ∧
  (∀ h hh, HE.InertAt h u → ∀ x, tr h hh x = x) ∧
  (∀ h hh i, (D.S i).1.comap (tr h hh).symm.toRingHom = (D.S i).1) ∧
  (∀ h hh x, {y | ∃ m : ℕ, (⇑(tr h hh))^[m] x = y}.Finite) ∧
  (∀ h hh, HE.Fr p h u D.d → ∀ x : D.L,
      D.ph (algebraMap D.L _ x) = algebraMap D.L _ (tr h hh x)) ∧
  (∀ x, ∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ h hh, h ∈ N → tr h hh x = x)

def DecompositionActsOnCurve : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ u ∈ PL, ∀ D : Dat p l n g π c u, ∃ tr, IsDecompositionActionOnCurve D tr

def TowerAutomorphismLift₂ : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ u ∈ PL, ∀ (D : Dat p l n g π c u) tr, IsDecompositionActionOnCurve D tr →
    ∀ h (hh : HE.act h u = u) (gh : twT (kF (K := K) p) D.L D.A l (Set.range D.S) ≃+*
        twT (kF (K := K) p) D.L D.A l (Set.range D.S)),
      (∀ x : D.L, gh (algebraMap _ _ x) = algebraMap _ _ (tr h hh x)) →
      ∃ e : E, π e = h ∧ ∀ τ τ' : towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S),
        (∀ x, τ' (gh x) = gh (τ x)) → ((D.al τ' : π.ker) : E) = e * (D.al τ : E) * e⁻¹

def CuspClassesInvariant : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ (e : E) (i : Fin n), ∃ f ∈ π.ker,
      MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype) =
        MulAut.conj f • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)

end FrobeniusDatumAction
end G
end PadicSections
