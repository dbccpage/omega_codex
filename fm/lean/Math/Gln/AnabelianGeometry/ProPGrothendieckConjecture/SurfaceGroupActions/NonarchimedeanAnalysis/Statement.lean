import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
def EquidistantAmalgamEq : Prop := ∀ (k L M : Type) [NormedField k] [IsAlgClosed k] [NormedField L] [NormedField M] [IsUltrametricDist L] [IsUltrametricDist M] (i : k →+* L) (j : k →+* M) (w : k) (x : L) (y : M),
  0 < ‖w‖ → ‖w‖ < 1 → Isometry i → Isometry j → (∀ a, ‖x - i a‖ = ‖y - j a‖) →
  ∃ (E : Type) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E) (_ : IsAlgClosed E) (e : L →+* E) (f : M →+* E), Isometry e ∧ Isometry f ∧ e.comp i = f.comp j ∧ e x = f y
def ValuesAtPlaces : Prop := ForAllFunctionFieldCharts fun k Ω _ _ _ _ _ ι t B =>
  (∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V → ∃ φ : V →+* k, ∀ x : V, V.valuation (x.1 - algebraMap k Ω (φ x)) < 1 ∧ vl ι x.1 V = ι (φ x)) ∧
  (∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V → ∀ (x : Ω) (c : k), V.valuation (x - algebraMap k Ω c) < 1 → x ∈ V ∧ vl ι x V = ι c) ∧
  (∀ c : k, ∃ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V ∧ V.valuation (t - algebraMap k Ω c) < 1) ∧
  (∀ (s : Ω ≃ₐ[k⟮t⟯] Ω) (V : ValuationSubring Ω), (IsPlaceTrivialOnConstants k V → IsPlaceTrivialOnConstants k (s • V)) ∧ (V ∈ PlacesOffFiniteSet ι t B → s • V ∈ PlacesOffFiniteSet ι t B) ∧ vl ι t (s • V) = vl ι t V ∧
    ∀ f, (f ∈ s • V ↔ s⁻¹ f ∈ V) ∧ vl ι f (s • V) = vl ι (s⁻¹ f) V) ∧
  (∀ V ∈ PlacesOffFiniteSet ι t B, ∀ W ∈ PlacesOffFiniteSet ι t B, vl ι t W = vl ι t V → ∃ s : Ω ≃ₐ[k⟮t⟯] Ω, W = s • V) ∧ Dense (vl ι t '' PlacesOffFiniteSet ι t B)
def FibreSeparatingPrimitiveElement : Prop := ForAllFunctionFieldCharts fun k Ω _ _ _ _ _ ι t B => ∀ H : OpenSubgroup (Ω ≃ₐ[k⟮t⟯] Ω), H.toSubgroup.FiniteIndex ∧ ∃ (β : Ω) (Z : Finset _) (K : ℝ) (M : ℕ), ∀ V ∈ PlacesOffFiniteSet ι t (B ∪ Z),
  β ∈ V ∧ ‖vl ι β V‖ ≤ K * max 1 ‖vl ι t V‖ ^ M ∧ ∀ s : Ω ≃ₐ[k⟮t⟯] Ω, vl ι β (s • V) = vl ι β V ↔ s ∈ H
def CoordinatesOverSmallField : Prop := ForAllFunctionFieldCharts fun k Ω C _ _ _ _ ι t _ => ∀ (n : Type) [Fintype n] (d m : ℕ) (β : Ω) (v : Fin m → n × Fin d → C[X]), ∃ (m' : ℕ) (u : Fin m' → n → Ω),
  ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V → t ∈ V → β ∈ V → (∀ a i, u a i ∈ V) ∧ ∀ J : Submodule C (n → C),
    J = Submodule.span C (Set.range fun a i => ∑ j : Fin d, vl ι β V ^ (j : ℕ) * (v a (i, j)).eval (vl ι t V)) →
    J ≤ Submodule.span C {y ∈ J | ∀ i, y i ∈ ι.range} → J = Submodule.span C (Set.range fun a i => vl ι (u a i) V)
end ProPGrothendieck.SurfaceActionLimitTower.A
