import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.EntryProperties
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]
  {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {R : ℕ}

def co_d (w w' : List (Fin R)) : K := if w = w' then 1 else 0

theorem co_d_cons (w : List (Fin R)) (i : Fin R) (w' : List (Fin R)) :
    (co_d w (i :: w') : K) = ∑ k ∈ Finset.range (w.length + 1),
      (co_d (w.take k) [i] : K) * co_d (w.drop k) w' := by
  rw [Finset.sum_eq_single 1]
  · cases w with
    | nil => simp [co_d]
    | cons a r =>
      simp only [co_d, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      split_ifs <;> simp_all
  · intro k hk hk1
    simp only [co_d]
    rw [if_neg, zero_mul]
    intro h
    have e := congrArg List.length h
    rw [List.length_take] at e
    simp only [Finset.mem_range] at hk
    simp only [List.length_singleton] at e
    omega
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    simp [co_d]

variable (ι : ℤ_[p] →+* K) (c : K) (ρ : H0 →* MulAut F) (b : Fin R → (⊤ : Subgroup F))
  (μ : F → List (Fin R) → ℤ_[p])

theorem co_E_close (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ)
    (hiso : ∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖) (hι : ∀ z, ‖ι z‖ ≤ ‖z‖) (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (σ : H0) (ε : ℝ) (hε : 0 ≤ ε)
    (hcol : ∀ i w, ‖co_E p ι c ρ b μ σ w [i] - co_d w [i]‖ ≤ ε) :
    ∀ w' w, ‖co_E p ι c ρ b μ σ w w' - co_d w w'‖ ≤ ε := by
  intro w'
  induction w' with
  | nil => intro w; simp [co_d, co_E_nil p ι c ρ b μ h0 hM, hε]
  | cons i w' ih =>
    intro w
    rw [co_E_cons p ι c ρ b μ hM hiso hc0, co_d_cons, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun k _ => ?_
    have e : ∀ E1 E2 d1 d2 : K, E1 * E2 - d1 * d2 = (E1 - d1) * E2 + d1 * (E2 - d2) := by
      intros; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ε * 1 := mul_le_mul (hcol _ _) (co_E_le1 p ι c ρ b μ h0 hM hiso hι hc0 hc1 _ _ _)
            (norm_nonneg _) hε
        _ = ε := mul_one ε
    · rw [norm_mul]
      have hd : ‖(co_d (w.take k) [i] : K)‖ ≤ 1 := by
        simp only [co_d]; split_ifs <;> simp
      calc _ ≤ 1 * ε := mul_le_mul hd (ih _) (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
