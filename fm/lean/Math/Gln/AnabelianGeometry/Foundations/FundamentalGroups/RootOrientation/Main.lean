import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveTypes.ProperCase

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FamCut

def CompatibleRootPair {p l : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* HE.GK K} (C : CurveFamilyAnyGenus p l 0 K π) (b : ℕ) (s s' : ValuationSubring (HE.Cl K))
    (ζ ζ' : kF (K := K) p) : Prop :=
  ∀ (x : HPlace (kF (K := K) p) (C.L s)) (x' : HPlace (kF (K := K) p) (C.L s'))
      (alp : puncturedTowerGaloisGroup C s ![x] ≃ₜ* puncturedTowerGaloisGroup C s' ![x']) (f : π.ker),
      (∀ (sp : puncturedTowerGaloisGroup C s ![x]) (si : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)))
          (si' : towerGaloisGroup₂ (kF (K := K) p) (C.L s') (C.A s') l (Set.range (C.S s'))),
          FrattiniFrame.IsRes l sp si → FrattiniFrame.IsRes l (alp sp) si' → C.al s' si' = f * C.al s si * f⁻¹) →
      ∀ (W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (FrattiniFrame.labelledPlaces (C.S s) ![x]))
        (W' : towerPlace (kF (K := K) p) (C.L s') (C.A s') l (FrattiniFrame.labelledPlaces (C.S s') ![x'])),
        twOverSet _ (C.L s) {x} _ W.1 → twOverSet _ (C.L s') {x'} _ W'.1 →
        (twStab W).map alp.toMulEquiv.toMonoidHom = twStab W' →
        ∀ sp, FrattiniFrame.IsCanonicalGeneratorAtLevel l b ζ W sp ↔ FrattiniFrame.IsCanonicalGeneratorAtLevel l b ζ' W' (alp sp)

def IsRootOrientation {p l : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* HE.GK K} (C : CurveFamilyAnyGenus p l 0 K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Or : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p → Prop) : Prop :=
  (∀ b s, 1 ≤ b → s ∈ PL → ∃ ζ, Or b s ζ) ∧
  (∀ b s ζ ζ', 1 ≤ b → s ∈ PL → Or b s ζ → Or b s ζ' → ζ = ζ') ∧
  (∀ b s ζ, 1 ≤ b → s ∈ PL → Or b s ζ → IsPrimitiveRoot ζ (l ^ b)) ∧
  (∀ b s ζ, 1 ≤ b → s ∈ PL → Or (b + 1) s ζ → Or b s (ζ ^ l)) ∧
  (∀ b s ζ, 1 ≤ b → s ∈ PL → Or b s ζ → ∀ g : HE.GK K, Or b (HE.act g s) ζ) ∧
  (∀ b s s' ζ ζ', 1 ≤ b → s ∈ PL → s' ∈ PL → Or b s ζ → Or b s' ζ' → CompatibleRootPair C b s s' ζ ζ')

def RootOrientationExists : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∃ Or : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p → Prop, IsRootOrientation C PL Or

theorem famZ0_of_or {p l : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {π : E →* HE.GK K} (C : CurveFamilyAnyGenus p l 0 K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (hPL : ∀ (g : HE.GK K) s, s ∈ PL → HE.act g s ∈ PL)
    (Or : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p → Prop) (h : IsRootOrientation C PL Or) :
    ∃ ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p, PrimitiveCompatibleInvariantProperCase C PL ze := by
  classical
  obtain ⟨hE, hU, hP, hL, hG, hC⟩ := h
  refine ⟨fun b s => if h : ∃ ζ, Or b s ζ then h.choose else 1, ?_⟩
  have hS : ∀ b s, 1 ≤ b → s ∈ PL → Or b s (if h : ∃ ζ, Or b s ζ then h.choose else 1) := by
    intro b s hb hs
    rw [dif_pos (hE b s hb hs)]
    exact (hE b s hb hs).choose_spec
  intro b s hb hs
  refine ⟨hP b s _ hb hs (hS b s hb hs), ?_, fun g => ?_, fun s' hs' => hC b s s' _ _ hb hs hs'
    (hS b s hb hs) (hS b s' hb hs')⟩
  · exact hU b s _ _ hb hs (hL b s _ hb hs (hS (b + 1) s (by omega) hs)) (hS b s hb hs)
  · exact hU b _ _ _ hb (hPL g s hs) (hS b _ hb (hPL g s hs)) (hG b s _ hb hs (hS b s hb hs) g)

theorem unpuncturedFamilyRoots_of_orientation (hO : RootOrientationExists) : UnpuncturedFamilyRoots := by
  intro p l g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy C hg hOK
  obtain ⟨Or, hOr⟩ := hO p l g ka K E π c S₀ PL hy C hg hOK
  exact famZ0_of_or C PL (fun gg s hs => hy.2.2.2.2.2.2.2.2.2.1.2.1 gg s hs) Or hOr

end HR
end G
end PadicSections
