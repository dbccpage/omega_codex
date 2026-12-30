import Gln.GaussianModel.AllRanks.Limit.Chains
import Gln.GaussianModel.AllRanks.Chain.Fixed

namespace Grand.Limit

class FixedPlaces (n : outParam ℕ) [HasField n] (P : Type) extends Places n P where
  isFixed (p : P) : (chain p).IsFixed
  [action : MulAction (linearGL n) P]
  chain_smul (h : linearGL n) (p : P) : chain (h • p) = h.1 • chain p
  convex_act (h : linearGL n) {u : P → ℝ} : IsConvex u → IsConvex fun p => u (h • p)
  mirror : P → P
  chain_mirror (p : P) : chain (mirror p) = (chain p).fieldMirror
  convex_mirror {u : P → ℝ} : IsConvex u → IsConvex fun p => u (mirror p)

attribute [instance_reducible, instance] FixedPlaces.action
attribute [simp] FixedPlaces.chain_smul FixedPlaces.chain_mirror
export FixedPlaces (isFixed chain_smul mirror chain_mirror)

variable {n : ℕ} {P : Type}

structure IsPullback [Classes n P] (f : P → P) (T : Class P →ₐ[ℂ] Class P) : Prop where
  convex {u : P → ℝ} : IsConvex u → IsConvex fun p => u (f p)
  norm_le : ∃ C, ∀ x, ‖T x‖ ≤ C * ‖x‖
  map_of {u : P → ℝ} : Tame u → T (Classes.of u) = Classes.of fun p => u (f p)

class PlacesWithClasses (n : outParam ℕ) [HasField n] (P : Type) extends FixedPlaces n P, Classes (frank n) P

variable [HasField n]

variable (P) in
structure Symmetries [PlacesWithClasses n P] : Prop where
  act (h : linearGL n) : ∃ T, IsPullback (P := P) (h • ·) T ∧ ∀ x, num (T x) = ((𝔸.absDet h.1 ^ frank n)⁻¹ : ℝ) * num x
  reflect : ∃ T, IsPullback (P := P) mirror T
  exceptional : ∃ p₀ : P, (chain p₀).InTube ∧ ∀ E : P → ℝ, Tame E → 0 ≤ E → 0 < E p₀ →
    ∃ H : P → ℝ, IsFiniteMax H ∧ num (cls (z (P := P)) * cls E * cls H ^ (2 * frank n - 2)) ≠ 0

class Setting (n : outParam ℕ) [HasField n] (P : Type) extends PlacesWithClasses n P where
  two_le (P) : 2 ≤ frank n
  symmetries (P) : Symmetries P

variable [Setting n P]

noncomputable def pull (h : linearGL n) : Class P →ₐ[ℂ] Class P := ((Setting.symmetries P).act h).choose

noncomputable def reflect : Class P →ₐ[ℂ] Class P := (Setting.symmetries P).reflect.choose

theorem num_pull (h : linearGL n) (x : Class P) : num (pull h x) = ((𝔸.absDet h.1 ^ frank n)⁻¹ : ℝ) * num x := ((Setting.symmetries P).act h).choose_spec.2 x

variable (P)

include P in
theorem Setting.two_le_dim : 2 ≤ n := (Setting.two_le P).trans (frank_le n)

theorem isPullback_pull (h : linearGL n) : IsPullback (P := P) (h • ·) (pull h) := ((Setting.symmetries P).act h).choose_spec.1

theorem isPullback_reflect : IsPullback (P := P) mirror reflect := (Setting.symmetries P).reflect.choose_spec

theorem Setting.exceptional : ∃ p₀ : P, (chain p₀).InTube ∧ ∀ E : P → ℝ, Tame E → 0 ≤ E → 0 < E p₀ →
    ∃ H : P → ℝ, IsFiniteMax H ∧ num (cls (z (P := P)) * cls E * cls H ^ (2 * frank n - 2)) ≠ 0 := (Setting.symmetries P).exceptional

end Grand.Limit
