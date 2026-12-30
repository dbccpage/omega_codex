import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Lines
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.PrincipalUnitLogarithms
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem fin_one_apply_zero_eq_zero_iff {m : ℕ} (a : Fin 1 → ZMod (p ^ m)) : a 0 = 0 ↔ a = 0 :=
  ⟨fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h, fun h => by rw [h]; rfl⟩

theorem fin1_ext {m : ℕ} {a a' : Fin 1 → ZMod (p ^ m)} (h : a 0 = a' 0) : a = a' :=
  funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h

theorem levelCoeff_sum_C_mul_grp (hEV : GroupRingEvaluationRules p) {h m : ℕ} (μ : (Fin h → ZMod (p ^ m)) → ℤ_[p]) :
    levelCoeff₂ m (∑ b, C (μ b) * grp p (fun i => (((b i).val : ℕ) : ℤ_[p]))) = μ :=
  levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by
    obtain ⟨E, hE, hEC, -⟩ := ((hEV h).2.2 m ξ hξ).1
    rw [← hE, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, hEC, hE, ev_grp hEV hξ]
    have e : (fun i => PadicInt.toZModPow m ((((b i).val : ℕ) : ℤ_[p]))) = b :=
      funext fun i => by rw [map_natCast, ZMod.natCast_zmod_val]
    rw [e]

theorem dec_unique (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) {h n : ℕ} {x : Fin n → Fin h → ℤ_[p]}
    (hS : SpansSummandWithSumRelation p x) (hn : 3 ≤ n) (g : Fin n → padicIntMvPowerSeries p 1) (hg0 : ∀ c, constantCoeff (g c) = 0)
    (hg : ∀ m b, levelCoeff₂ m (∑ c, push p ![x c] (g c)) b = 0) : g = 0 := by
  have h1 : ∀ c m (a : Fin 1 → ZMod (p ^ m)), a 0 ≠ 0 → levelCoeff₂ m (g c) a = 0 := by
    intro c m a ha
    have e2 : (∑ c', ∑ a' : Fin 1 → ZMod (p ^ m), if a' 0 • vectorModPow m x c' = a 0 • vectorModPow m x c then
        levelCoeff₂ m (g c') a' else 0) = levelCoeff₂ m (g c) a := by
      refine (Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun c' _ hc' =>
        Finset.sum_eq_zero fun a' _ =>
          if_neg fun heq => ha (line_disj hS hn (Ne.symm hc') heq.symm)).trans ?_
      refine (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun a' _ ha' =>
        if_neg fun heq => ha' (fin1_ext (smul_cusp_left_injective hS hn heq))).trans ?_
      exact if_pos rfl
    have e := hg m (a 0 • vectorModPow m x c)
    rw [levelCoeff_sum_push hEV] at e
    beta_reduce at e
    rw [e2] at e
    exact e
  funext c
  refine zero_of_co hp2 hEV _ fun m a => ?_
  by_cases ha : a 0 = 0
  · have e := sum_levelCoeff_eq_constantCoeff hEV (g c) (m := m)
    rw [hg0 c, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun a' _ ha' =>
      h1 c m a' fun h0 => ha' ((fin_one_apply_zero_eq_zero_iff a').1 h0)] at e
    rw [(fin_one_apply_zero_eq_zero_iff a).1 ha]
    exact e
  · exact h1 c m a ha

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
