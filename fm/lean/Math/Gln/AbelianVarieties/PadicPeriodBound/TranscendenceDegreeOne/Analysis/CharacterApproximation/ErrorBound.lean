import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.CauchyEstimates

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG E.Cx Metric
open MumfordTateTateForms (tc zc rc rq pt)
open MvPowerSeries (coeff)
local notation "𝔱" => (2 * Real.pi * Complex.I : ℂ)
section
variable {n s : ℕ} {e : Fin n → ℕ} {ι Γ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [Fintype κ]
theorem commute_kronecker_jetMatrix {M : Matrix (ι × Γ × ExponentBox₅ e) (ι × Γ × ExponentBox₅ e) ℂ} (h : ∀ a σ a' σ', ∃ H, ∀ y x, M (a, σ, y) (a', σ', x) = jm e H y x) (F : PS n ℂ) :
    M * (1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix Γ Γ ℂ) ⊗ₖ jm e F) = (1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix Γ Γ ℂ) ⊗ₖ jm e F) * M := by
  ext ⟨a, σ, y⟩ ⟨a', σ', x⟩
  obtain ⟨H, p⟩ := h a σ a' σ'
  have : (jm e H * jm e F) y x = (jm e F * jm e H) y x := congrFun₂ (((jH e).map_mul H F).symm.trans ((congrArg _ (mul_comm H F)).trans ((jH e).map_mul F H))) y x
  simpa [Matrix.mul_apply, sum_prod_type, one_apply, p] using this
def cutP (κ : Type) (e : Fin n → ℕ) (F : PS n ℂ) : MvPolynomial (κ ⊕ Fin n) ℂ := ∑ x : ExponentBox₅ e, .C (coeff (mon x) F) * ∏ i, (.X (.inr i) - 1) ^ (x i : ℕ)
theorem jetMatrix_truncation (F : PS n ℂ) : jm e (∑ x : ExponentBox₅ e, .C (coeff (mon x) F) * ∏ i, MvPowerSeries.X i ^ (x i : ℕ)) = jm e F := by
  have p : ∀ x : ExponentBox₅ e, ∏ i, (MvPowerSeries.X i : PS n ℂ) ^ (x i : ℕ) = .monomial (mon x) 1 := fun x => by
    rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
  ext y x
  rw [jm, jm, mul_comm F, cut_ser e _ F, mul_comm, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [p, mul_left_comm, MvPowerSeries.coeff_C_mul, mul_comm]
theorem totalDegree_truncation_le {m : ℕ} (h : ∀ i, e i ≤ m) (F : PS n ℂ) : (cutP κ e F).totalDegree ≤ n * m := MvPolynomial.totalDegree_finsetSum_le fun x _ => by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ m fun i _ => ?_).trans_eq (by simp))
  refine (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul ((x i).2.le.trans (h i)) ((MvPolynomial.totalDegree_sub _ _).trans (c := 1) ?_)).trans_eq (mul_one _))
  simp
def polQ (e : Fin n → ℕ) (P : MvPolynomial κ (Fn n)) : MvPolynomial (κ ⊕ Fin n) ℂ := ∑ a ∈ P.support, cutP κ e (tc (P.coeff a)) * ∏ k, .X (.inl k) ^ a k
theorem degreeOf_truncatedPoly_le {m : ℕ} (h : ∀ i, e i ≤ m) (P : MvPolynomial κ (Fn n)) (k) : (polQ e P).degreeOf k ≤ n * m + P.totalDegree :=
  (MvPolynomial.degreeOf_le_totalDegree _ _).trans (MvPolynomial.totalDegree_finsetSum_le fun a l => (MvPolynomial.totalDegree_mul _ _).trans
    (add_le_add (totalDegree_truncation_le h _) ((MvPolynomial.totalDegree_finset_prod _ _).trans (by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree l))))
def cH (B : Type) : PS n ℂ →+* (B → SS s n) := (Pi.constRingHom B _).comp MvPowerSeries.C
theorem eval_truncatedPoly_eq {B R : Type} [Ring R] (β : (B → SS s n) →+* R) (h : ∀ F F', jm e F = jm e F' → β (cH B F) = β (cH B F')) (P : MvPolynomial κ (Fn n)) (φ : κ → B → SS s n) :
    β ((polQ e P).eval₂ ((cH B).comp MvPowerSeries.C) (Sum.elim φ fun i => cH B (1 + .X i))) = β (∑ a ∈ P.support, cH B (tc (P.coeff a)) * ∏ k, φ k ^ a k) := by
  rw [polQ, MvPolynomial.eval₂_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.eval₂_mul, map_mul, map_mul, ← h _ _ (jetMatrix_truncation _)]
  simp [cutP, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sum]
variable {x : Fin s → ℂ} {H : (Fin n → ℂ) × (Fin s → ℂ) → ℂ}
theorem bi_prod {H : κ → _} (h : ∀ k, AnalyticAt ℂ (H k) ((0 : Fin n → ℂ), x)) (a : κ → ℕ) : bi x (fun p => ∏ k, H k p ^ a k) = ∏ k, bi x (H k) ^ a k := by
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa using bi_const (x := x) (n := n) 1
  | insert k t l i =>
    simp only [Finset.prod_insert l]
    rw [bi_mul (H := fun p => H k p ^ a k) ((h k).fun_pow _) (Finset.analyticAt_fun_prod _ fun k _ => (h k).fun_pow _), i]
    congr 1
    induction a k with
    | zero => simpa using bi_const (x := x) (n := n) 1
    | succ j i => simp only [pow_succ]; rw [bi_mul (H := fun p => H k p ^ j) ((h k).fun_pow _) (h k), i]
theorem bi_unit (h : AnalyticAt ℂ H (0, x)) (o : H (0, x) ≠ 0) : IsUnit (bi x H) := .of_mul_eq_one (bi x fun p => (H p)⁻¹) (by
  rw [← bi_mul h (h.fun_inv o), bi_congr (H' := fun _ => 1) ((h.continuousAt.eventually_ne o).mono fun p a => mul_inv_cancel₀ a), bi_const]; simp)
theorem ind_dvd {B R : Type} [CommRing R] {E : B → Prop} {_ : DecidablePred E} {G : B → R} (h : ∀ b, ¬E b → IsUnit (G b)) : G ∣ fun b => if E b then 0 else 1 :=
  ⟨fun b => if E b then 0 else Ring.inverse (G b), funext fun b => by
    rw [Pi.mul_apply]; split_ifs with a; exacts [(mul_zero _).symm, (Ring.mul_inverse_cancel _ (h b a)).symm]⟩
theorem err_le {a w η : ℝ} {μ : ℕ} {t : ℝ} (h : w ^ μ * a ≤ Real.exp t) (a0 : 0 ≤ a) (η0 : 0 < η) (l : η ≤ w) : a ≤ Real.exp (t - μ * Real.log η) := by
  rw [Real.exp_sub, ← Real.log_pow, Real.exp_log (pow_pos η0 _), le_div_iff₀ (pow_pos η0 _), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ η0.le l _) a0).trans h
end

end TranscendenceDegreeOne.E
