import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.WittAction.Translation
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet ValuedModule RankModule Set Pointwise
open WittVector (ofPadicInt)

noncomputable section

namespace LocalComparison.DistributionModel

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] [IsPrimeFieldClosure K p] {M : RankModule K} {S : Margins}
  (X : DistributionModel p dep M S) {T : Finset (WittIndex dep)} {θ θ₀ : ℝ}

local notation "wt" => Finsupp.weight (R := ℕ) (normalizedWeight p (dep := dep))

theorem distributionsAt_le_of_forall_eval_eq_zero {G : Type} {w : G → ι → ℤ_[p]}
    {z : ι → WittVector p K} (vanish : ∀ F ∈ normalizedWeightLE p K dep 1 S.N,
      (∀ g, F ∈ vanishingOrderGE (ofPadicInt p K <| w g ·) (normalizedWeight p) θ) →
        eval K dep z F = 0)
    {J : M.Sub Unit} (heavy : ∀ r : _ → ℝ, S.N ≤ ∑ β, r β → ⨅ β, (X.y β).step (r β) ≤ J)
    (near : ∀ g, X.distributionsAt T (ofPadicInt p K <| w g ·) (θ₀ + θ + 10 * S.Δ) ≤ J) :
    X.distributionsAt T z θ₀ ≤ J := by
  refine Sub.toSubmodule_le_toSubmodule.1 fun m hm => by_contra fun notMem => ?_
  obtain ⟨φ, ne_zero, killed : ∀ ⦃v⦄, v ∈ J.toSubmodule → φ v = 0⟩ :=
    Submodule.exists_le_ker_of_notMem notMem
  have inside : m ∈ X.window.toSubmodule := (Sub.mem_inf.1 hm).1
  choose u raises expansion using fun β y => (X.isTranslation β).add_div_mem y z
  let c (y) (E : _ → _) := orderedProduct K (fun β => u β y (E β)) m
  let F (y) : JetRing K dep :=
    ∑ E ∈ Fintype.piFinset (fun β => (u β y).support), φ (c y E) • monomial (∑ β, E β) 1
  have value (y ε) : eval K dep ε (F y) =
      φ (orderedProduct K (fun β => (X.translation β (y + ε) / X.translation β z).val) m) := by
    simp [F, c, ← congrFun (expansion _ y) ε, map_polynomialMap, monomial_sum_one, mul_comm]
  have block {y} {E : _ → _} (β) : u β y (E β) ∈ X.blockOperators β := (raises β y _).1.1
  have killed_of_low {y E} (o) (low : ∀ ω, ∑ β, (ω β : ℝ) < S.N →
      X.projectedProduct o ω (fun β => u β y (E β)) m ∈ J.toSubmodule) : φ (c y E) = 0 := by
    refine killed (X.mem_of_forall_projectedProduct_mem o fun ω => ?_)
    obtain lt | le := lt_or_ge (∑ β, (ω β : ℝ)) S.N
    · exact low ω lt
    · exact heavy _ le (mem_iInf.2 (projectedProduct_mem_step_y block inside))
  have degree : F 0 ∈ normalizedWeightLE p K dep 1 S.N := sum_mem fun E _ => by
    obtain le | large := le_total (wt (∑ β, E β)) S.N
    · exact Submodule.smul_mem _ _ (weightLE_mono le (monomial_mem_weightLE ..))
    have zero : φ (c 0 E) = 0 := killed_of_low 0 fun ω low => by
      obtain ⟨β, -, lt⟩ := Finset.exists_lt_of_sum_lt (low.trans_le (large.trans_eq (map_sum ..)))
      have empty : X.projectedProduct 0 ω (fun β => u β 0 (E β)) = 0 :=
        projectedProduct_eq_zero (level_mul_eq_zero (raises β 0 (E β)).2 lt)
      simp [empty, -Sub.mem_toSubmodule]
    simp [zero]
  have high (g) : F (ofPadicInt p K <| w g ·) ∈ weightGE K (normalizedWeight p) θ := by
    set y := (ofPadicInt p K <| w g ·)
    refine sum_mem fun E _ => ?_
    obtain le | small := le_total θ (wt (∑ β, E β))
    · exact Submodule.smul_mem _ _ (weightGE_anti le (monomial_mem_weightGE ..))
    have moves (β) : u β y (E β) ∈ X.moving β (z β.1) (y β.1) (θ + 10 * S.Δ) := by
      have light : wt (E β) ≤ θ := by
        grw [← small, map_sum, ← Finset.single_le_sum (by simp [weight_nonneg]) (Finset.mem_univ β)]
      exact moving_mono (by linarith [X.Δ_pos]) (raises β y _).1
    have zero : φ (c y E) = 0 := killed_of_low _ fun ω low => by
      have ne (β) : ω β ≠ .last _ := fun top => by
        have hS := X.isAdmissible
        have le : (p : ℝ) ^ (S.a + 1) ≤ ∑ γ, (ω γ : ℝ) := by
          simpa [top] using
            Finset.single_le_sum (fun γ _ => (ω γ).1.cast_nonneg (α := ℝ)) (Finset.mem_univ β)
        nlinarith [hS.mul_add_le_pow_div_two, hS.le_ρ, hS.N_pos]
      refine near g ?_
      simpa only [add_assoc] using! X.projectedProduct_mem_distributionsAt moves ne hm
    simp [zero]
  have shift (y) : WittJet.translate dep y (F 0) = F y := eval_injective (p := p) <| by
    simp only [eval_translate_eq_eval_add, value, zero_add]
  refine ne_zero ?_
  calc φ m = eval K dep z (F 0) := by simp [value]
    _ = 0 := vanish _ degree fun g => by simpa only [mem_vanishingOrderGE, shift] using high g

end LocalComparison.DistributionModel
