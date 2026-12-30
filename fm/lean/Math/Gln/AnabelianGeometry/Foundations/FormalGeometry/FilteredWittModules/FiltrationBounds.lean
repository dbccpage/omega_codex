import Gln.AnabelianGeometry.Foundations.FormalGeometry.FilteredWittModules.WordOperators

noncomputable section

namespace PadicSections
namespace G
namespace FiltrationBounds

open TruncatedWittModel HzMdG PsiSemilinearData WordOperators

variable {W : Type} [CommRing W] {p : W} {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

theorem fmono (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) {m m' : ℕ} (h : m ≤ m') :
    G.F κ m ≤ G.F κ m' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hA
  exact monotone_nat_of_le_succ (h11 κ) h

theorem T_pres (G : Geo W p ι q) (hA : G.IsGeometricModel) (d : ι → Fin q) (κ m : ℕ) (hm : G.N κ ≤ m)
    (x : G.A κ) (hx : x ∈ G.F κ m) : G.T d κ x ∈ G.F κ m := by
  have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h19⟩ := hA
  exact h19 κ d m hm x (fmono G hA' κ (Nat.le_succ m) hx)

theorem T_down (G : Geo W p ι q) (hA : G.IsGeometricModel) (d : ι → Fin q) (κ j : ℕ)
    (x : G.A κ) (hx : x ∈ G.F κ (G.N κ + (j + 1))) : G.T d κ x ∈ G.F κ (G.N κ + j) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h19⟩ := hA
  exact h19 κ d (G.N κ + j) (Nat.le_add_right _ _) x hx

theorem tw_pres (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ m : ℕ) (hm : G.N κ ≤ m) (u : List (ι → Fin q))
    (x : G.A κ) (hx : x ∈ G.F κ m) : tw G κ u x ∈ G.F κ m := by
  induction u using List.reverseRecOn with
  | nil => exact hx
  | append_singleton u d ih =>
    rw [tw_concat, Module.End.mul_apply]; exact T_pres G hA d κ m hm _ ih

theorem tw_down (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ j : ℕ) (u : List (ι → Fin q))
    (x : G.A κ) (hx : x ∈ G.F κ (G.N κ + j)) : tw G κ u x ∈ G.F κ (G.N κ + (j - u.length)) := by
  induction u using List.reverseRecOn with
  | nil => show (1 : Module.End (PowerQuotientRing W p κ) (G.A κ)) x ∈ _; simpa using hx
  | append_singleton u d ih =>
    rw [tw_concat, Module.End.mul_apply]
    rcases Nat.lt_or_ge u.length j with h | h
    · have e : j - u.length = (j - (u ++ [d]).length) + 1 := by simp; omega
      rw [e] at ih
      exact T_down G hA d κ _ _ ih
    · have e : j - (u ++ [d]).length = 0 := by simp; omega
      have e2 : j - u.length = 0 := by omega
      rw [e2] at ih; rw [e]
      exact T_pres G hA d κ _ (by omega) _ ih

theorem tw_pow (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (u : List (ι → Fin q)) (hu : u ≠ [])
    (j : ℕ) (x : G.A κ) (hx : x ∈ G.F κ (G.N κ + j)) : ((tw G κ u) ^ j) x ∈ G.F κ (G.N κ) := by
  induction j generalizing x with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply]
    apply ih
    have h1 := tw_down G hA κ (j + 1) u x hx
    have hl : 1 ≤ u.length := List.length_pos_iff.mpr hu
    exact fmono G hA κ (by omega) h1

theorem absorb (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (x : G.A κ) :
    ∃ n, ∀ u : List (ι → Fin q), n ≤ u.length → tw G κ u x ∈ G.F κ (G.N κ) := by
  have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := hA
  obtain ⟨m, hm⟩ := h12 κ x
  refine ⟨m, fun u hu => ?_⟩
  have := tw_down G hA' κ m u x (fmono G hA' κ (Nat.le_add_left m (G.N κ)) hm)
  rwa [show m - u.length = 0 by omega, Nat.add_zero] at this

theorem hp_good (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (d : ι → Fin q) :
    ∃ c, ∀ m, ∀ x ∈ G.F κ m, hp G κ d * x ∈ G.F κ (m + c) := by
  have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := hA
  let S : Submonoid (G.A κ) :=
    { carrier := {a | ∃ c, ∀ m, ∀ x ∈ G.F κ m, a * x ∈ G.F κ (m + c)}
      one_mem' := ⟨0, fun m x hx => by simpa using hx⟩
      mul_mem' := by
        rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
        refine ⟨cb + ca, fun m x hx => ?_⟩
        rw [mul_assoc, ← add_assoc]
        exact ha _ _ (hb m x hx) }
  have : hp G κ d ∈ S := by
    unfold hp
    exact Submonoid.prod_mem _ fun i _ => Submonoid.pow_mem _ (h16 κ i) _
  exact this

end FiltrationBounds
end G
end PadicSections
