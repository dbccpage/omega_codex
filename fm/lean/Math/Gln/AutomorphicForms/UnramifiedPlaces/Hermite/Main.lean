import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.Positivity
import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.DecompositionGroups
import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.GaloisCovers

namespace UnramifiedPlaces
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory
open Maass.Legs (CoverPoint)
variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem HasTower.finite (t : HasTower Θ) (N : Cover Θ Z) {S : Set Nat.Primes} (fin : S ∈ cofinite) {n : ℕ} (ne : n ≠ 0) :
    {V : Subgroup Z | V.Normal ∧ IsOpen (V : Set Z) ∧ V.index ∣ n ∧ ∀ p ∈ S, ∀ (Ω : Lin) [Tensor Ω] (x : CoverPoint N Ω),
      Z.HasLength x.periods (Real.log p) → ∀ u ∈ x.periods, Z.pos u = 0 → u ∈ V}.Finite := by
  obtain ⟨K, _, α, φ, h⟩ := QuaternionForms.exists_presentsCover Θ.cover
  have := h.integral
  obtain ⟨T, κ', A', tower⟩ := t.tower h
  obtain ⟨X, ψ, k⟩ := h.exists_extension N
  obtain ⟨κ, A⟩ := QuaternionForms.Translations.Integral.out X
  choose o above few using exists_place_finite_open_normal_subgroups A' tower X
  obtain ⟨_, c⟩ := A.crossing
  exact (finite_unramified c (A.splits above fun v => (A.nonempty_completion (o v)).some) few fin ne).subset fun V ⟨a, b, d, un⟩ =>
    ⟨a, b, d, fun p m => inertia_le_of_forall k (above (some p)) a b (ne_zero_of_dvd_ne_zero ne d) (un p m)⟩

set_option linter.unusedVariables false in
theorem eventually_mem_of_unramified (eq : Equipped L) (abs : IsAbsolute N) {S : Set Nat.Primes} (fin : S ∈ cofinite) {n : ℕ} (ne : n ≠ 0) :
    ∀ᶠ z in 𝓝 1, ∀ V : Subgroup Z, V.Normal → IsOpen (V : Set Z) → V.index ∣ n →
      (∀ p ∈ S, ∀ (Ω : Lin) [Tensor Ω] (x : CoverPoint N Ω), Z.HasLength x.periods (Real.log p) → ∀ u ∈ x.periods, Z.pos u = 0 → u ∈ V) → z ∈ V := by
  filter_upwards [((hasTower eq Θ).finite N fin ne).eventually_all.2 fun V m => m.2.1.eventually_mem V.one_mem] with z h V a b d un
  exact h V ⟨a, b, d, un⟩

end UnramifiedPlaces
