import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

section Fam

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

structure MarkedFamilyData (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] (π : E →* HE.GK K) where
  Fm : PlaceCalculusFamily K
  aK : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p)
  al : ∀ u, MarkedLineGaloisGroup l (aK u) ≃ₜ* π.ker

def IsValidFamilyData (F : MarkedFamilyData p l n π) : Prop :=
  ∃ hn : F.Fm.n = n, F.Fm.PL = PL ∧
  (∀ u ∈ PL, (∀ i, F.Fm.a u (Fin.cast hn.symm i) = Option.map Subtype.val (F.aK u i)) ∧
    ∃ d : ℕ, HE.DegIs p u d ∧ PtNorm (F.aK u) ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (F.aK u i) = F.aK u i) ∧ Mark π.ker c l (F.aK u) (F.al u) ∧
    ∃ ph : MarkedLineTower l (F.aK u) ≃+* MarkedLineTower l (F.aK u), FixesLineCoordinate l (F.aK u) ph ∧ ActsAsPowOnConstants l (F.aK u) (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ Rel π.ker l (F.aK u) ph (F.al u) e) ∧
  (∀ (g : HE.GK K) u, u ∈ PL → ∀ i, F.Fm.a (HE.act g u) i = Option.map (⇑g) (F.Fm.a u i)) ∧
  (∀ (g : HE.GK K) u, u ∈ PL → ∀ gh : MarkedLineTower l (F.aK u) ≃+* MarkedLineTower l (F.aK (HE.act g u)),
    gh (tM l _) = tM l _ → (∀ x y : kF (K := K) p, (y : HE.Cl K) = g x → gh (cM l _ x) = cM l _ y) →
    ∃ e : E, π e = g ∧ ∀ τ τ', (∀ x, τ' (gh x) = gh (τ x)) →
      ((F.al (HE.act g u) τ' : π.ker) : E) = e * (F.al u τ : E) * e⁻¹) ∧
  (∀ m b (g : HE.GK K), g ∈ F.Fm.Gla m b ↔ (∀ z : HE.Cl K, z ^ (l ^ b) = 1 → g z = z) ∧
    ∃ e : E, π e = g ∧ ∃ f ∈ π.ker, ∀ x ∈ π.ker, (e * x * e⁻¹)⁻¹ * (f * x * f⁻¹) ∈ frattiniSeries l π.ker m) ∧
  ∀ b u, 1 ≤ b → u ∈ PL → IsPrimitiveRoot (F.Fm.ze b u) (l ^ b) ∧
    ∀ g : HE.GK K, F.Fm.ze b (HE.act g u) = F.Fm.ze b u

end Fam

end HR
end G
end PadicSections
