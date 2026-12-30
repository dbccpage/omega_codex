import Gln.GaussianModel.Cohomology.Weil.Cohomology
import Gln.GaussianModel.Cohomology.Weil.Nilpotent
import Gln.GaussianModel.Cohomology.Weil.Transversal

namespace GaussianCohomology.Weil

open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace

variable {F k R : Type} [Field F] [Fintype F] [Field k] [Algebra F k] [OpField R] [Algebra k R] {X₀ : Variety F} [X₀.Projective] [X₀.IsSmooth]
  {E : Variety k} [E.Projective] [E.IsSmooth] {o : ClassSpace E R} {d : ℕ} (p : X₀.PureDim d)
include p

variable (k R) in
theorem trace_frob : trace (graph (R := R) (X₀.frob k))ᵀ = X₀.qPowerFrobenius.fixed.ncard := by
  rw [trace_transpose, trace_frobenius _ R (p.extend k) (isFrobenius_frob k X₀) (splits_card F k), (bijOn_fixed_frob X₀ k).ncard_eq]

variable [Infinite k] [IsHard (lin R)] [AlgClosed R] (O : IsOrigin o)
include O

theorem alternating_trace : (appEven (graph (R := R) (X₀.frob k))ᵀ).trace ℝ _ - (appOdd o (graph (X₀.frob k))ᵀ).trace ℝ _ / 2 = X₀.qPowerFrobenius.fixed.ncard :=
  (O.trace_formula _).symm.trans (trace_frob k R p)

theorem norm_eigenvalue {g : (X₀.extend k).G} (a : (X₀.extend k).Ample g) (j : ℤ) (α : ℂ) :
    (EigenAt (appEven (mult (logLine g))) (appEven (graph (R := R) (X₀.frob k))ᵀ) (j - d) α → Even j ∧ ‖α‖ ^ 2 = Fintype.card F ^ j) ∧
    (EigenAt (appOdd o (mult (logLine g))) (appOdd o (graph (X₀.frob k))ᵀ) (j - d) α → Odd j ∧ ‖α‖ ^ 2 = Fintype.card F ^ j) := by
  have f := isFrobenius_frob k X₀
  have n := isNilpotent_push_frob (k := k) R p
  have H := hodge_even R (p.extend k) a
  have H' := hodge_odd (p.extend k) a O
  have e : (Fintype.card F : ℝ) ^ d * Fintype.card F ^ (j - d) = Fintype.card F ^ j := by rw [← zpow_natCast, ← zpow_add₀ (by simp), add_sub_cancel]
  exact ⟨fun h => ⟨by simpa using h.even H, (((acts_even R _).dilates f n g).norm_eq H h).trans e⟩,
    fun h => ⟨let ⟨i, _⟩ := h.even H'; ⟨i - 1, by omega⟩, (((acts_odd _ o).dilates f n g).norm_eq H' h).trans e⟩⟩

end GaussianCohomology.Weil
