import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevOnLine.FrobeniusAtPoint
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevOnLine.MovingAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ChebotarevPointChoice

open Polynomial HE LineArithmeticStep ConstantResidueUnique ChebotarevFiniteFieldSplit ChebotarevPoints SeparableGeneratorBezout

variable (p : ℕ) [Fact p.Prime]

theorem bad_fin {w₀ : RatFuncZModClosure p} (hw₀ : w₀ ∈ kF p) {w₁ : Option (RatFuncZModClosure p)} (hw₁ : ∀ w ∈ w₁, w ∈ kF p) :
    {x : RatFuncZModClosure p | ∃ j, x ^ (p ^ j) = w₀ ∨ w₀ ^ (p ^ j) = x ∨
      ∃ w ∈ w₁, x ^ (p ^ j) = w ∨ w ^ (p ^ j) = x}.Finite := by
  have h0 := (FrobeniusOrbitFinite.orbit_fin p hw₀).union (ConstantFixingAutomorphism.range_fin p hw₀)
  rcases w₁ with _ | w
  · refine h0.subset ?_
    rintro x ⟨j, hj | hj | ⟨w, hw, _⟩⟩
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨j, hj⟩
    · exact absurd hw (by simp)
  · have hw : w ∈ kF p := hw₁ w rfl
    refine ((h0.union (FrobeniusOrbitFinite.orbit_fin p hw)).union (ConstantFixingAutomorphism.range_fin p hw)).subset ?_
    rintro x ⟨j, hj | hj | ⟨w', hw', hj | hj⟩⟩
    · exact Or.inl (Or.inl (Or.inl ⟨j, hj⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, hj⟩))
    · cases hw'; exact Or.inl (Or.inr ⟨j, hj⟩)
    · cases hw'; exact Or.inr ⟨j, hj⟩

theorem pick (hC : WeakChebotarevFunctionField) {n : ℕ} (dd : Fin n → SeparablePolynomialData p) (N : Subgroup (RatFuncZModGaloisGroup p))
    (hdN : ∀ c : RatFuncZModGaloisGroup p, (∀ i, ∀ ρ ∈ (dd i).R, c ρ = ρ) → c ∈ N)
    (Si : Set (ValuationSubring (RatFunc (ZMod p)))) (hSi : Si.Finite)
    (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) [FiniteDimensional (RatFunc (ZMod p)) L]
    [IsGalois (RatFunc (ZMod p)) L] (σ : RatFuncZModGaloisGroup p)
    (hRL : ∀ i, ∀ ρ ∈ (dd i).R, ρ ∈ L) (hfix : ∀ i, ∀ ρ ∈ (dd i).R, σ ρ = ρ)
    {l f s b : ℕ} (hf : 1 ≤ f) (hlb : l ^ b ≠ 0) (hb : l ^ b ∣ p ^ f - 1)
    {ω : RatFuncZModClosure p} (hω : Orb p (f * s) ω) (hωL : ω ∈ L) (hσω : σ ω = ω)
    {w₀ : RatFuncZModClosure p} (hw₀ : w₀ ∈ kF p) {w₁ : Option (RatFuncZModClosure p)} (hw₁ : ∀ w ∈ w₁, w ∈ kF p)
    {y ζ : RatFuncZModClosure p} (hyL : y ∈ L) (hy : y ^ (l ^ b) = FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p))
    (hζ : ζ ∈ kF p) (hσy : σ y = ζ * y) :
    ∃ (a : RatFuncZModClosure p) (d : ℕ), Orb (p ^ f) d a ∧ s ∣ d ∧ Avoid (p ^ f) d a w₀ w₁ ∧
      FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a ^ (((p ^ f) ^ d - 1) / l ^ b) = ζ ∧
      SplitOff p N Si (p ^ f) d a ∧
      ∀ z ∈ L, z ∈ kF p → σ z = z ^ ((p ^ f) ^ d) := by
  classical
  set B := (⋃ i, {a : RatFuncZModClosure p | aeval a (dd i).D = 0}) ∪
    {a : RatFuncZModClosure p | a ∈ kF p ∧ ∃ k, ∃ W : ValuationSubring (RatFuncZModClosure p),
      W.valuation (cX p - a ^ (p ^ k)) < 1 ∧
      W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ∈ Si} ∪
    {x : RatFuncZModClosure p | ∃ j, x ^ (p ^ j) = w₀ ∨ w₀ ^ (p ^ j) = x ∨
      ∃ w ∈ w₁, x ^ (p ^ j) = w ∨ w ^ (p ^ j) = x} with hB
  have hBf : B.Finite :=
    ((Set.finite_iUnion fun i => FrobeniusOrbitFinite.roots_fin p (dd i).D (dd i).D0).union
      (ExceptionalPlacesFinite₂.finite_points_over_finite_set p Si hSi)).union (bad_fin p hw₀ hw₁)
  obtain ⟨a, haC, haB⟩ := ((cheb_pts p hC L σ).diff hBf).nonempty
  simp only [hB, Set.mem_union, Set.mem_iUnion, not_or] at haB
  obtain ⟨⟨hD, hS⟩, hO⟩ := haB
  have hak : a ∈ kF p := by
    obtain ⟨m, hm, _⟩ := haC
    exact (FrobeniusPeriodicSubfield.mem_sub (F := RatFuncZModClosure p) p).mpr ⟨m, hm.1, hm.2.1⟩
  refine ⟨a, FrobeniusAtPoint.pt p dd N hdN Si L σ hRL hfix hf hlb hb hω hωL hσω hw₀ hw₁ hyL hy hζ hσy
    haC (fun i h => hD ⟨i, h⟩) (fun k W hW hW' => hS ⟨hak, k, W, hW, hW'⟩)
    (fun j h => hO ⟨j, Or.inl h⟩) (fun w hw j h => hO ⟨j, Or.inr (Or.inr ⟨w, hw, Or.inl h⟩)⟩)
    (fun j h => hO ⟨j, Or.inr (Or.inl h)⟩)
    (fun w hw j h => hO ⟨j, Or.inr (Or.inr ⟨w, hw, Or.inr h⟩)⟩)⟩

end ChebotarevPointChoice
end G
end PadicSections
