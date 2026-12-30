import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PoleFunctions
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.DescentStatement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

structure FilteredFunctionFieldFamily where
  O : Type
  AF : Filter O
  k : Type
  [fk : Field k]
  L : O → Type
  [fL : ∀ o, Field (L o)]
  [aL : ∀ o, Algebra k (L o)]
  c : ∀ o, HPlace k (L o)
  DX : Subring (O → k)
  AA : Subring ((o : O) → L o)
  F : Type
  [fF : Field F]
  cl : DX →+* F
  N : Type
  [fN : Field N]
  k1 : Subfield N
  io : F →+* N
  Si : Type
  [gS : Group Si]
  [act : MulSemiringAction Si N]
  c1 : HPlace k1 N
  cL : AA →+* N

attribute [instance] FilteredFunctionFieldFamily.fk FilteredFunctionFieldFamily.fL FilteredFunctionFieldFamily.aL FilteredFunctionFieldFamily.fF FilteredFunctionFieldFamily.fN FilteredFunctionFieldFamily.gS FilteredFunctionFieldFamily.act

def ModXAx (p g : ℕ) (M : FilteredFunctionFieldFamily) : Prop :=
  p.Prime ∧ IsAlgClosed M.k ∧ CharP M.k p ∧ PadicSections.V.IsAlgebraicOverFiniteField M.k ∧
  (∀ o, IsFunField M.k (M.L o) ∧ IsGenus M.k (M.L o) (g : ℤ)) ∧
  CharP M.F p ∧ PerfectRing M.F p ∧ Infinite M.F ∧ Function.Surjective M.cl ∧
  (∀ ta : M.DX, M.cl ta = 0 ↔ ∀ᶠ o in M.AF, (ta : M.O → M.k) o = 0) ∧
  (∀ ta : M.DX, M.cl ta ≠ 0 → ∀ᶠ o in M.AF, (ta : M.O → M.k) o ≠ 0) ∧
  (∀ x : M.F, M.io x ∈ M.k1) ∧ IsAlgClosed M.k1 ∧
  (∀ y ∈ M.k1, ∃ P : Polynomial M.F, P ≠ 0 ∧ (P.map M.io).eval y = 0) ∧
  IsFunField M.k1 M.N ∧ IsGenus M.k1 M.N (g : ℤ) ∧ IsFieldDescentData M.Si M.N M.k1 ∧
  (∀ (s : M.Si) (x : M.F), s • M.io x = M.io x) ∧
  (∀ σ : M.k1 ≃+* M.k1, (∀ (x : M.F) (h : M.io x ∈ M.k1), σ ⟨M.io x, h⟩ = ⟨M.io x, h⟩) →
    ∃ s : M.Si, ∀ y : M.k1, s • (y : M.N) = (σ y : M.N)) ∧
  (∀ (s : M.Si) (y : M.N), y ∈ M.c1.1 ↔ s • y ∈ M.c1.1) ∧
  (∀ ta ∈ M.DX, (fun o => algebraMap M.k (M.L o) (ta o)) ∈ M.AA) ∧
  (∀ Y ∈ M.AA, ∀ᶠ o in M.AF, ∀ V : HPlace M.k (M.L o), V ≠ M.c o → Y o ∈ V.1) ∧
  (∀ (ta : M.DX) (h : (fun o => algebraMap M.k (M.L o) ((ta : M.O → M.k) o)) ∈ M.AA),
    M.cL ⟨_, h⟩ = M.io (M.cl ta)) ∧
  (∀ Y : M.AA, M.cL Y = 0 ↔ ∀ᶠ o in M.AF, (Y : (o : M.O) → M.L o) o = 0) ∧
  (∀ y : M.N, y ∈ Set.range M.cL ↔
    (∀ s : M.Si, s • y = y) ∧ ∀ V : HPlace M.k1 M.N, V ≠ M.c1 → y ∈ V.1) ∧
  ∀ (Y : M.AA) (j : ℕ), PoleEx M.c1 j (M.cL Y) → ∀ᶠ o in M.AF, PoleEx (M.c o) j ((Y : (o : M.O) → M.L o) o)

end HR
end G
end PadicSections
