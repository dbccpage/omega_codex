import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.Multiplicativity
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]
  {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {R : ℕ}

def co_E (ι : ℤ_[p] →+* K) (c : K) (ρ : H0 →* MulAut F) (b : Fin R → (⊤ : Subgroup F))
    (μ : F → List (Fin R) → ℤ_[p]) (σ : H0) (w w' : List (Fin R)) : K :=
  ι (AA p b μ (ρ σ) w w') * c ^ w.length / ((σ : padicInertiaSubgroup p) • c) ^ w'.length

variable (ι : ℤ_[p] →+* K) (c : K) (ρ : H0 →* MulAut F) (b : Fin R → (⊤ : Subgroup F))
  (μ : F → List (Fin R) → ℤ_[p])

theorem scaledWordBasisMatrix_eq_of_mem (σ : padicInertiaSubgroup p) (h : σ ∈ H0) (w w' : List (Fin R)) :
    ScaledWordBasisMatrix p ι c ρ b μ σ w w' = co_E p ι c ρ b μ ⟨σ, h⟩ w w' := by
  simp [ScaledWordBasisMatrix, co_E, h]

theorem co_E_le (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (hiso : ∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖)
    (hι : ∀ z, ‖ι z‖ ≤ ‖z‖) (hc0 : 0 < ‖c‖) (σ : H0) (w w' : List (Fin R)) :
    ‖co_E p ι c ρ b μ σ w w'‖ ≤ ‖c‖ ^ (w.length - w'.length) := by
  by_cases hl : w.length < w'.length
  · rw [co_E, co_A_lt p h0 hM _ w w' hl]
    simp only [map_zero, zero_mul, zero_div, norm_zero]
    positivity
  · push Not at hl
    rw [co_E, norm_div, norm_mul, norm_pow, norm_pow, hiso]
    have h1 : ‖ι (AA p b μ (ρ σ) w w')‖ ≤ 1 := (hι _).trans (PadicInt.norm_le_one _)
    calc ‖ι (AA p b μ (ρ σ) w w')‖ * ‖c‖ ^ w.length / ‖c‖ ^ w'.length
        ≤ 1 * ‖c‖ ^ w.length / ‖c‖ ^ w'.length := by gcongr
      _ = ‖c‖ ^ (w.length - w'.length) := by rw [one_mul, pow_sub₀ _ hc0.ne' hl, div_eq_mul_inv]

theorem co_E_le1 (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (hiso : ∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖)
    (hι : ∀ z, ‖ι z‖ ≤ ‖z‖) (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (σ : H0) (w w' : List (Fin R)) :
    ‖co_E p ι c ρ b μ σ w w'‖ ≤ 1 :=
  (co_E_le p ι c ρ b μ h0 hM hiso hι hc0 σ w w').trans (pow_le_one₀ (norm_nonneg _) hc1.le)

theorem co_E_nil (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (σ : H0) (w : List (Fin R)) :
    co_E p ι c ρ b μ σ w [] = if w = [] then 1 else 0 := by
  rw [co_E, co_A_nil p h0 hM]
  split_ifs with h
  · subst h; simp
  · simp

theorem co_E_cons (hM : IsMagnusSeries₂ p b μ) (hiso : ∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖)
    (hc0 : 0 < ‖c‖) (σ : H0) (w : List (Fin R)) (i : Fin R) (w' : List (Fin R)) :
    co_E p ι c ρ b μ σ w (i :: w') = ∑ k ∈ Finset.range (w.length + 1),
      co_E p ι c ρ b μ σ (w.take k) [i] * co_E p ι c ρ b μ σ (w.drop k) w' := by
  have hs : ((σ : padicInertiaSubgroup p) • c) ≠ 0 := by
    rw [← norm_pos_iff, hiso]; exact hc0
  rw [co_E, co_A_cons p hM, map_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : c ^ w.length = c ^ (w.take k).length * c ^ (w.drop k).length := by
    rw [← pow_add, ← List.length_append, List.take_append_drop]
  rw [co_E, co_E, map_mul, hl, List.length_cons, List.length_singleton]
  field_simp
  ring
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
