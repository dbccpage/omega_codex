import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.ComparisonPoint
import Gln.AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
import Gln.AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

set_option backward.isDefEq.respectTransparency false
open PP HarderNarasimhan HarderNarasimhan.FrobeniusContact Polynomial
def gz (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, v + 1; 0, 1]
section
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}
def dat (hk : ∀ v w : Fin k, ((v : ℕ) : K) = (w : ℕ) → v = w) (z : Fin k → M.F) (R : ℕ) : Data M k where
  g v := intCastMatrix₂ K (gz v)
  det v := by simp [intCastMatrix₂, gz, det_fin_two]
  apart v w n e := n (hk _ _ (by simpa [intCastMatrix₂, gz] using e.symm))
  z v := intPart R (z v)
  R _ := R
  int _ := intLab_intPart _ _
theorem lin_eq {D : Data M k} (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) (v) (s : K) : D.lin v (s, 1) = s + (v + 1) := by
  simp [Data.lin, hg, intCastMatrix₂, gz]
theorem ev_vec (s : K) {e : ℕ} {f : K[X]} (h : f.degree < e) (w : M.W) : act M.W (evRow (s, 1) e) (vec e f w) () = f.eval s • w := by
  conv_rhs => rw [← sum_C_mul_X_pow_eq f, ← sum_fin _ (by simp) h, eval_finset_sum, Finset.sum_smul]
  rw [act_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [evRow, FrobeniusContact.vec, smul_smul, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_comm]
theorem pid {x y z : K[X]} (h : x * y = z) (i j : ℕ) : z ^ j * (i.descFactorial j • x ^ (i - j)) = x ^ i * (i.descFactorial j • y ^ j) := by
  rcases lt_or_ge i j with g | g
  · simp [Nat.descFactorial_of_lt g]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le g
  rw [← h, Nat.add_sub_cancel_left, nsmul_eq_mul, nsmul_eq_mul]
  ring
end
variable {A : Arith} {k : ℕ} {D : Data A.M k} (hg : ∀ v, D.g v = intCastMatrix₂ ℚ (gz v))
include hg
theorem off (s : ℕ) : D.Off (s, 1) := ⟨by simp, fun v => by rw [lin_eq hg]; positivity⟩
theorem tay : Tay (fun s => D.fib (s, 1)) k (2 * D.RR + 1) := by
  intro b t u hu
  have o := off hg
  simp only [D.fib_step (o _)] at hu ⊢
  obtain ⟨e, e₁, e₂, γ, hγ, hu⟩ : ∃ e ≤ D.idx b, e ≤ 2 * D.RR + 1 ∧ u ∈ el ((D.Gam e).map (evRow ((t : ℚ), 1) e)) := by
    rcases le_total (D.idx b) (2 * D.RR + 1) with l | l
    · exact ⟨_, le_rfl, l, hu⟩
    · exact ⟨_, l, le_rfl, by rw [D.ev_Gam_top (o t) (Nat.lt_succ_self _)]; trivial⟩
  rcases e.eq_zero_or_pos with rfl | e0
  · exact ⟨0, (congrFun hu ()), fun s j => by simp⟩
  have bs : ∀ (a : ℚ) e i, bas !![1, a; 0, 1] e i = (X + C a) ^ i := fun a e i => by simp [bas, rowLinearForm]
  have gv : ∀ v, D.g v = !![1, (v : ℚ) + 1; 0, 1] := fun v => by
    rw [hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [intCastMatrix₂, gz]
  obtain ⟨δ, rfl⟩ : ∃ δ, act A.M.W (formMat !![1, -(t : ℚ); 0, 1] e) δ = γ :=
    ⟨act _ (formMat _ e)⁻¹ γ, by rw [act_act, mul_nonsing_inv _ (formMat_det (by simp [det_fin_two]) e).isUnit, act_one]⟩
  have sm : ∀ c : ℕ → ℚ, ∑ r ∈ Finset.range (2 * D.RR + 1), c r • (if h : r < e then δ ⟨r, h⟩ else 0) = ∑ r : Fin e, c r • δ r :=
    fun c => by
      rw [← Finset.sum_subset (Finset.range_mono e₂) fun r _ a => by rw [dif_neg (by simpa using a), _root_.smul_zero],
        Finset.sum_range]
      simp
  refine ⟨fun r => if h : r < e then δ ⟨r, h⟩ else 0, ?_, fun s j => ?_⟩
  · refine Eq.trans ?_ (congrFun hu ())
    rw [act_act, evRow_mul_formMat, act_apply, Finset.sum_eq_single ⟨0, e0⟩ (fun r _ a => by
      simp [evRow, show r.1 ≠ 0 from fun o => a (Fin.ext o)]) (by simp)]
    simp [evRow, e0]
  let P : ℚ[X] := ∏ v : Fin k, (X + C ((v : ℚ) + 1))
  let τ : ℚ[X] →ₗ[ℚ] ℚ[X] := LinearMap.mulLeft ℚ (P ^ j) ∘ₗ derivative ^ j
  have τe : ∀ a i, τ ((X + C a) ^ i) = P ^ j * (i.descFactorial j • (X + C a) ^ (i - j)) := fun a i => by
    rw [← iterate_derivative_X_add_pow, ← Module.End.pow_apply]; rfl
  have dg : ∀ s : Finset (Fin k), ((∏ v ∈ s, (X + C ((v : ℚ) + 1))) ^ j).natDegree ≤ k * j := fun s => by
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left _ ((natDegree_prod_le _ _).trans ?_)).trans (mul_comm _ _).le)
    simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact s.card_le_univ.trans (card_fin _).le
  have m : (D.Gam e).map (opMat τ e (e + k * j)) ≤ D.Gam (e + k * j) := le_iInf fun v =>
    (Sub.map_mono _ (iInf_le _ v)).trans (flag_map_le_flag (A := fun j : ℕ => (D.z v).step (D.R v - j))
      (A' := fun j : ℕ => (D.z v).step (D.R v - j)) _ (D.det v) τ id
      (fun i r l => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 l) _)) fun i l =>
        ⟨i.descFactorial j • (∏ w ∈ Finset.univ.erase v, (X + C ((w : ℚ) + 1))) ^ j,
          low_of_lt ((natDegree_smul_le _ _).trans_lt ((dg _).trans_lt (by change _ < e + k * j - i; omega))), by
          rw [gv, bs, τe, show rowLinearForm !![1, (v : ℚ) + 1; 0, 1] 0 = X + C ((v : ℚ) + 1) by simp [rowLinearForm]]
          exact pid (Finset.mul_prod_erase _ _ (Finset.mem_univ v)) i j⟩)
  have l : e + k * j ≤ D.idx (b - k * j) := by
    rw [Data.idx] at e₁ ⊢
    rw [← Nat.cast_mul, Int.ceil_sub_natCast]
    omega
  have := D.ev_Gam_mono (o s).1 l ⟨_, m ⟨_, hγ, rfl⟩, rfl⟩
  have c : P.eval (s : ℚ) ^ j * j.factorial ≠ 0 := mul_ne_zero (pow_ne_zero _ (by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simp only [eval_add, eval_X, eval_C]; positivity)) (by positivity)
  rw [sm, ← Submodule.smul_mem_iff _ c]
  refine (congrArg (· ∈ el _) (?_ : _ = act _ (evRow ((s : ℚ), 1) _) (act _ (opMat τ e (e + k * j)) (act _ _ δ)) ())).mpr this
  rw [act_formMat, map_sum, map_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [act_opMat_vec _ _ (low_bas _ r.2), bs, τe, ev_vec _ (low_mul (dg _) (low_of_lt ((natDegree_smul_le _ _).trans_lt
    (natDegree_pow_le.trans_lt (by have := r.2; rw [natDegree_X_add_C]; omega)))) le_rfl), smul_smul,
    Nat.descFactorial_eq_factorial_mul_choose]
  congr 1
  simp only [eval_mul, eval_pow, nsmul_eq_mul, eval_natCast, eval_add, eval_X, eval_C, Nat.cast_mul, sub_eq_add_neg, P]
  ring

end PeriodBoundJetGap.Gap.Crv
