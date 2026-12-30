import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TateAlgebraDivision.GaussNorms
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {h k : ℕ}

def torsionSeries (k : ℕ) (i : Fin h) : MvPowerSeries (Fin h) ℂ_[p] := (1 + MvPowerSeries.X i) ^ (p ^ k) - 1
def oneAddXMonomial (a : Fin h → ZMod (p ^ k)) : MvPowerSeries (Fin h) ℂ_[p] := ∏ m, (1 + MvPowerSeries.X m) ^ (a m).val

theorem sum_zmod_val_eq_sum_range {A : Type} [AddCommMonoid A] (k : ℕ) (φ : ℕ → A) :
    ∑ b : ZMod (p ^ k), φ b.val = ∑ e ∈ Finset.range (p ^ k), φ e := by
  refine Finset.sum_nbij' (fun b => b.val) (fun e => (e : ZMod (p ^ k))) ?_ ?_ ?_ ?_ ?_
  · intro b _; exact Finset.mem_range.2 (ZMod.val_lt b)
  · intro e _; exact Finset.mem_univ _
  · intro b _; exact ZMod.natCast_zmod_val b
  · intro e he
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 he)]
  · intro b _; rfl

theorem norm_coeff_monomialDivQuotRem_le₂ (k n l : ℕ) : ‖(monomialDivQuotRem p (p ^ k) n).2.coeff l‖ ≤ p * torsionPointRadius p k ^ n := by
  have hρ := rho_radius_pos p k
  rcases le_or_gt (p ^ k) l with hl | hl
  · rw [coeff_monomialDivQuotRem_snd_eq_zero p (pow_pos (Fact.out : p.Prime).pos k) n l hl, norm_zero]; positivity
  · have h1 := (norm_coeff_monomialDivQuotRem_le p k n).1 l
    have h2 : torsionPointRadius p k ^ (p ^ k) ≤ torsionPointRadius p k ^ l := pow_le_pow_of_le_one hρ.le (rho_radius_le_one p k) hl.le
    calc _ ≤ ‖(monomialDivQuotRem p (p ^ k) n).2.coeff l‖ * (p * torsionPointRadius p k ^ (p ^ k)) :=
          le_mul_of_one_le_right (norm_nonneg _) (one_le_p_mul_radius_pow p k)
      _ ≤ ‖(monomialDivQuotRem p (p ^ k) n).2.coeff l‖ * (p * torsionPointRadius p k ^ l) := by gcongr
      _ = p * (‖(monomialDivQuotRem p (p ^ k) n).2.coeff l‖ * torsionPointRadius p k ^ l) := by ring
      _ ≤ _ := by gcongr

open Polynomial in
theorem exists_X_pow_division (k n : ℕ) : ∃ γ : ZMod (p ^ k) → ℂ_[p], (∀ b, ‖γ b‖ ≤ p * torsionPointRadius p k ^ n) ∧
    (X : ℂ_[p][X]) ^ n = ((1 + X) ^ (p ^ k) - 1) * (monomialDivQuotRem p (p ^ k) n).1 + ∑ b, C (γ b) * (1 + X) ^ b.val := by
  have hρ := rho_radius_pos p k
  set R := (monomialDivQuotRem p (p ^ k) n).2 with hR
  refine ⟨fun b => (taylor (-1) R).coeff b.val, fun b => ?_, ?_⟩
  · show ‖(taylor (-1) R).coeff b.val‖ ≤ _
    rw [taylor_coeff]
    refine norm_polynomial_eval_le_of_coeff_bound p (ρ := 1) (by simp) (by positivity) fun l => ?_
    rw [hasseDeriv_coeff, norm_mul, one_pow, mul_one]
    calc _ ≤ 1 * (p * torsionPointRadius p k ^ n) :=
          mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ _) (norm_coeff_monomialDivQuotRem_le₂ p k n _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [sum_zmod_val_eq_sum_range p k (fun e => C ((taylor (-1) R).coeff e) * (1 + X) ^ e), monomialDivQuotRem_eq p (p ^ k) n, onePlusXPowSubOne,
      add_comm X 1, ← hR]
    congr 1
    conv_lhs => rw [← sum_taylor_eq R (-1)]
    rw [sum_over_range' _ (by simp) (p ^ k) (by rw [natDegree_taylor]; exact R_natDeg p k n)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [add_comm]

theorem gaussNormLe_one_add_X (i : Fin h) : HasTateGaussNormLe p k (1 + MvPowerSeries.X i : MvPowerSeries (Fin h) ℂ_[p]) 1 :=
  gaussNormLe_add p (gaussNormLe_one p) (gaussNormLe_mono p (gaussNormLe_X p i) (rho_radius_le_one p k))

theorem exists_prod_eq_prod_add_sum_mul (s : Finset (Fin h)) (om F A G : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (b : Fin h → ℝ)
    (hF : ∀ m, HasTateGaussNormLe p k (F m) (b m)) (hA : ∀ m, HasTateGaussNormLe p k (A m) (b m)) (hG : ∀ m, HasTateGaussNormLe p k (G m) (b m))
    (he : ∀ m, F m = om m * A m + G m) :
    HasTateGaussNormLe p k (∏ m ∈ s, F m) (∏ m ∈ s, b m) ∧ ∃ g : Fin h → MvPowerSeries (Fin h) ℂ_[p],
      (∀ i, HasTateGaussNormLe p k (g i) (∏ m ∈ s, b m)) ∧ ∏ m ∈ s, F m = ∏ m ∈ s, G m + ∑ i, om i * g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using gaussNormLe_one p, 0, fun i => gaussNormLe_zero p (by simp), by simp⟩
  | insert m s hm ih =>
    obtain ⟨h1, g, hg, e⟩ := ih
    simp only [Finset.prod_insert hm]
    refine ⟨gaussNormLe_mul p (hF m) h1, fun i => G m * g i + if i = m then A m * ∏ m ∈ s, F m else 0, fun i => ?_, ?_⟩
    · refine gaussNormLe_add p (gaussNormLe_mul p (hG m) (hg i)) ?_
      split_ifs
      · exact gaussNormLe_mul p (hA m) h1
      · exact gaussNormLe_zero p (nonneg_of_gaussNormLe p (gaussNormLe_mul p (hA m) h1))
    · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        mul_left_comm _ (G m), ← Finset.mul_sum]
      rw [he m]
      linear_combination (G m) * e

theorem exists_monomial_division (k : ℕ) (M : Fin h →₀ ℕ) : ∃ (γ : (Fin h → ZMod (p ^ k)) → ℂ_[p])
    (g : Fin h → MvPowerSeries (Fin h) ℂ_[p]), (∀ a, ‖γ a‖ ≤ (p : ℝ) ^ h * ∏ m, torsionPointRadius p k ^ M m) ∧
    (∀ i, HasTateGaussNormLe p k (g i) ((p : ℝ) ^ h * ∏ m, torsionPointRadius p k ^ M m)) ∧
    MvPowerSeries.monomial M (1 : ℂ_[p]) = ∑ a, γ a • oneAddXMonomial p a + ∑ i, torsionSeries p k i * g i := by
  classical
  have hρ := rho_radius_pos p k
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  choose γ hγ he using exists_X_pow_division p k
  have hb : ∏ m, ((p : ℝ) * torsionPointRadius p k ^ M m) = (p : ℝ) ^ h * ∏ m, torsionPointRadius p k ^ M m := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨-, g, hg, e⟩ := exists_prod_eq_prod_add_sum_mul p (k := k) Finset.univ (torsionSeries p k) (fun m => MvPowerSeries.X m ^ M m)
    (fun m => Polynomial.aeval (MvPowerSeries.X m) (monomialDivQuotRem p (p ^ k) (M m)).1)
    (fun m => ∑ b, MvPowerSeries.C (γ (M m) b) * (1 + MvPowerSeries.X m) ^ b.val)
    (fun m => p * torsionPointRadius p k ^ M m)
    (fun m => gaussNormLe_mono p (gaussNormLe_pow p (gaussNormLe_X p m) _) (le_mul_of_one_le_left (by positivity) hp))
    (fun m => gaussNormLe_aeval_X p m _ (by positivity) (norm_coeff_monomialDivQuotRem_le p k (M m)).2)
    (fun m => gaussNormLe_sum p _ (by positivity) fun b _ =>
      gaussNormLe_mono p (gaussNormLe_mul p (gaussNormLe_C p _) (gaussNormLe_pow p (gaussNormLe_one_add_X p m) _)) (by simpa using hγ (M m) b))
    (fun m => by
      have := congrArg (Polynomial.aeval (MvPowerSeries.X m : MvPowerSeries (Fin h) ℂ_[p])) (he (M m))
      simpa [torsionSeries, map_sum, MvPowerSeries.algebraMap_apply] using this)
  refine ⟨fun a => ∏ m, γ (M m) (a m), g, fun a => ?_, fun i => hb ▸ hg i, ?_⟩
  · rw [← hb, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => hγ _ _
  · have h1 : MvPowerSeries.monomial M (1 : ℂ_[p]) = ∏ m, (MvPowerSeries.X m : MvPowerSeries (Fin h) ℂ_[p]) ^ M m := by
      rw [MvPowerSeries.monomial_one_eq]
      exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    rw [h1, e, Fintype.prod_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib, MvPowerSeries.smul_eq_C_mul, map_prod, oneAddXMonomial]

end
end AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
