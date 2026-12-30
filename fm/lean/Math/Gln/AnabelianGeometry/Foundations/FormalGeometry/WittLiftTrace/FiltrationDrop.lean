import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.WordPowers

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrG1

open TruncatedWittModel

theorem trace_congr {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Submodule R M)
    (f g : Module.End R M) (e : f = g) (hf : ∀ x ∈ P, f x ∈ P) (hg : ∀ x ∈ P, g x ∈ P) :
    LinearMap.trace R P (f.restrict hf) = LinearMap.trace R P (g.restrict hg) := by
  subst e; rfl

theorem tw_snoc {W : Type} [CommRing W] {p : W} {Sg : Type} (X : Model W p Sg) (κ : ℕ)
    (u : List Sg) (d : Sg) (a : X.A κ) : X.ModelWordOperator κ (u ++ [d]) a = X.T d κ (X.ModelWordOperator κ u a) := by
  rw [GeoOfTrWp.tw_append]
  simp [Model.ModelWordOperator]

variable {W : Type} [CommRing W] {p : W} {Sg : Type} (X : Model W p Sg) (κ : ℕ)
  (F : ℕ → Submodule (PowerQuotientRing W p κ) (X.A κ)) (N : ℕ)

theorem tw_keep (hmono : ∀ m, F m ≤ F (m + 1))
    (hc : ∀ d m, N ≤ m → ∀ a ∈ F (m + 1), X.T d κ a ∈ F m) (u : List Sg) :
    ∀ m, N ≤ m → ∀ a ∈ F m, X.ModelWordOperator κ u a ∈ F m := by
  induction u using List.reverseRecOn with
  | nil => intro m _ a ha; simpa [Model.ModelWordOperator] using ha
  | append_singleton u d ih =>
    intro m hm a ha
    rw [tw_snoc]
    exact hc d m hm _ (hmono m (ih m hm a ha))

theorem tw_drop (hmono : ∀ m, F m ≤ F (m + 1))
    (hc : ∀ d m, N ≤ m → ∀ a ∈ F (m + 1), X.T d κ a ∈ F m) (u : List Sg) (hu : u ≠ []) :
    ∀ m, N < m → ∀ a ∈ F m, X.ModelWordOperator κ u a ∈ F (m - 1) := by
  obtain ⟨u', d, rfl⟩ : ∃ u' d, u = u' ++ [d] := ⟨u.dropLast, u.getLast hu, (List.dropLast_append_getLast hu).symm⟩
  intro m hm a ha
  rw [tw_snoc]
  have h1 := tw_keep X κ F N hmono hc u' m (le_of_lt hm) a ha
  have hm' : m = (m - 1) + 1 := by omega
  rw [hm'] at h1
  exact hc d (m - 1) (by omega) _ h1

end GeoOfTrG1
end G
end PadicSections
