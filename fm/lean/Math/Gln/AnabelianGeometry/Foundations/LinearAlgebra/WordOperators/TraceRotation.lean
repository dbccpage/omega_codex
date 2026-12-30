import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.RankOneTrace

noncomputable section

namespace PadicSections
namespace G
namespace WordRotation

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def RestrictedWordOperator₂ (M : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ) (u : List Sg) :
    Module.End (PowerQuotientRing W p κ) (M.L κ) :=
  (M.ModelWordOperator κ u).restrict (TracePowerCommute.tw_L M hT κ u)

theorem rw_apply (M : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ)
    (u : List Sg) (y : M.L κ) : ((RestrictedWordOperator₂ M hT κ u y : M.L κ) : M.A κ) = M.ModelWordOperator κ u y := rfl

theorem rw_append (M : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ)
    (a b : List Sg) : RestrictedWordOperator₂ M hT κ (a ++ b) = RestrictedWordOperator₂ M hT κ b * RestrictedWordOperator₂ M hT κ a := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rw [Module.End.mul_apply, rw_apply, rw_apply, rw_apply, TracePowerCommute.tw_append, Module.End.mul_apply]

theorem rot (M : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ)
    [Module.Free (PowerQuotientRing W p κ) (M.L κ)] [Module.Finite (PowerQuotientRing W p κ) (M.L κ)]
    (e : ℕ → Sg) (n : ℕ) (hn : 0 < n) (hper : ∀ x, e (x + n) = e x) (m : ℕ) :
    ∀ s, LinearMap.trace _ _ ((RestrictedWordOperator₂ M hT κ ((List.range n).map (fun y => e (s + y)))) ^ m) =
      LinearMap.trace _ _ ((RestrictedWordOperator₂ M hT κ ((List.range n).map e)) ^ m)
  | 0 => by simp
  | s + 1 => by
    rw [← rot M hT κ e n hn hper m s]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : (List.range (k + 1)).map (fun y => e (s + y)) =
        [e s] ++ (List.range k).map (fun y => e (s + 1 + y)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.singleton_append, add_zero]
      congr 1
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      congr 1
      omega
    have h2 : (List.range (k + 1)).map (fun y => e (s + 1 + y)) =
        (List.range k).map (fun y => e (s + 1 + y)) ++ [e s] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      congr 2
      rw [← hper s]
      congr 1
      omega
    rw [h1, h2, rw_append, rw_append, TracePowerCommute.trace_pow_comm]

end WordRotation
end G
end PadicSections
