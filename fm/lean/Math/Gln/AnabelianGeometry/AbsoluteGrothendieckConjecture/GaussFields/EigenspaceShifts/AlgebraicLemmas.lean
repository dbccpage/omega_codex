import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.EigenspaceShifts.Eigenspaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.OrderedMonomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.BoundingCochain

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.R1

open Matrix AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.ScalarCommutators

theorem exists_sub_toZModPow_val_eq_pow_mul {p : ℕ} [Fact p.Prime] (k : ℕ) (x : ℤ_[p]) :
    ∃ c : ℤ_[p], x - ((PadicInt.toZModPow k x).val : ℤ_[p]) = (p : ℤ_[p]) ^ k * c := by
  have hmem : x - ((PadicInt.toZModPow k x).val : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, by rw [← hc, mul_comm]⟩

theorem orderedMonomial_matrix_map {R R' : Type*} [Semiring R] [Semiring R'] {n h q : ℕ} (f : R →+* R')
    (V : Fin h → Matrix (Fin n) (Fin n) R) (a : Fin h → ZMod q) :
    (orderedMonomial V a).map f = orderedMonomial (fun i => (V i).map f) a := by
  unfold orderedMonomial
  change (RingHom.mapMatrix f) (List.ofFn fun i => V i ^ (a i).val).prod = _
  rw [map_list_prod, List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp [Function.comp, map_pow]

theorem orderedMonomial_zero {R : Type*} [Monoid R] {h q : ℕ} (V : Fin h → R) :
    orderedMonomial V (0 : Fin h → ZMod q) = 1 := by
  simp [orderedMonomial]

theorem bijective_of_twisted_cocycle {G L M : Type*} [Group G] [Field L] [AddCommGroup M] [Module L M]
    (T : G → M →+ M) (c : G → G → L) (πs : G → L → L)
    (hsemi : ∀ σ (a : L) (x : M), T σ (a • x) = πs σ a • T σ x)
    (hrel : ∀ σ τ (x : M), T σ (T τ x) = c σ τ • T (σ * τ) x) (h1 : ∀ x, T 1 x = x)
    (hc : ∀ σ τ, c σ τ ≠ 0) (hfix : ∀ σ τ ρ, πs σ (c τ ρ)⁻¹ = (c τ ρ)⁻¹) (σ : G) :
    Function.Bijective (T σ) := by
  constructor
  · intro x y hxy
    have := congrArg (T σ⁻¹) hxy
    rw [hrel, hrel, inv_mul_cancel, h1, h1] at this
    exact smul_right_injective M (hc _ _) this
  · intro u
    refine ⟨(c σ σ⁻¹)⁻¹ • T σ⁻¹ u, ?_⟩
    rw [hsemi, hrel, mul_inv_cancel, h1, hfix, inv_smul_smul₀ (hc _ _)]

end AbsoluteGrothendieck.GaussFields.R1

end
