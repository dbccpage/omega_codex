import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.FiniteTest

noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Finset

variable {P E : Type} [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E}

variable (Ω) in
structure Strip : Type 1 where
  (y ξ : Ω)
  {J : Type}
  [fintype : Fintype J]
  j₀ : J
  u : J → Ω
  K : ℕ

attribute [instance] Strip.fintype

namespace Strip
variable (T : Strip Ω) (ord : E →+ P → ℝ) {V z : P → ℝ} {j : ℕ} {p : P} {a : ℝ}

variable (V z) in
structure Cuts : Prop where
  fast : z = (-ord T.ξ)⁺
  on (p : P) : (∀ i, 0 < ord (T.u i) p) → ord (T.u T.j₀) p ≤ V p ∧ ∀ i, ord T.y p ≤ ord (T.u i) p + T.K * z p

def cut (j : ℕ) : Bool ⊕ T.J → Ω := Sum.elim (cond · (T.y + (2 * j) • T.ξ) T.y) (2 • T.u · - T.y)

def core (j : ℕ) : P → ℝ := univ.inf' univ_nonempty (ord <| T.cut j ·)

open Grand.Limit in
theorem concave [Divisors P] {ord : E →+ P → ℝ} (unit : ∀ φ, ord φ ∈ units P) (j) : IsConvex (-T.core ord j) :=
  inf'_induction (p := fun u : P → ℝ => IsConvex (-u)) _ _ (fun _ x _ y => neg_inf (α := P → ℝ) .. ▸ Divisors.sup_mem x y) fun _ _ => Divisors.unit_mem (neg_mem (unit _))

variable {T ord}

theorem core_le (i) : T.core ord j ≤ ord (T.cut j i) := inf'_le _ (mem_univ i)

theorem le_core : a ≤ T.core ord j p ↔ a ≤ ord T.y p - 2 * j * (-ord T.ξ)⁺ p ∧ ∀ i, a ≤ 2 * ord (T.u i) p - ord T.y p := by
  have : ord T.y p - 2 * j * (-ord T.ξ)⁺ p = min (ord T.y p + 2 * j * ord T.ξ p) (ord T.y p) := by
    change _ - _ * max (-_) 0 = _
    rw [mul_max_of_nonneg _ _ (by positivity), ← min_sub_sub_left]; simp
  rw [this, le_min_iff, and_comm (b := a ≤ ord T.y p)]; simp [core, cut]

namespace Cuts
variable (h : T.Cuts ord V z)
include h

theorem nonneg (p) : 0 ≤ z p := h.fast ▸ posPart_nonneg (-ord T.ξ) p

theorem inside (pos : 0 < T.core ord j p) : T.core ord j p ≤ V p - j * z p ∧ T.core ord j p ≤ V p ∧ ord T.y p ∈ Set.Ioc 0 (2 * V p) := by
  obtain ⟨x, y⟩ := le_core.1 (le_refl (T.core ord j p))
  rw [← h.fast] at x
  have z0 := mul_nonneg j.cast_nonneg (h.nonneg p)
  have := (h.on p fun i => by linarith only [x, y i, pos, z0]).1
  and_intros <;> linarith only [x, y T.j₀, pos, z0, this]

end Cuts
end Strip
end FormsAsCovers.Summit.Far.Steady
