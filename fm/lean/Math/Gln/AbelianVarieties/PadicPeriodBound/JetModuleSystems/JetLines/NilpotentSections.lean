import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LevelStatements
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Part03
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.LevelEstimates

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
set_option backward.isDefEq.respectTransparency false
namespace Li
open PP HarderNarasimhan HarderNarasimhan.FrobeniusContact Polynomial PeriodBoundJetGap.Gap.Crv
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} {B : Type} [Fintype B] [DecidableEq B]
def row (l : K[X] →ₗ[K] K) (e : ℕ) : Matrix Unit (Fin e) K := fun _ m => l (X ^ (m : ℕ))
theorem row_mul (l : K[X] →ₗ[K] K) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (h : ∀ i < e, (T (X ^ i)).degree < e') :
    row l e' * opMat T e e' = row (l ∘ₗ T) e := by
  ext _ i
  change _ = l (T _)
  conv_rhs => rw [← sum_C_mul_X_pow_eq (T _), ← sum_fin _ (by simp) (h i i.2), map_sum]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [C_mul', map_smul, smul_eq_mul, mul_comm]; rfl
def car {e : ℕ} (Γ : M.Sub (Fin e)) (U : M.Sub Unit) : Submodule K (K[X] →ₗ[K] K) where
  carrier := {l | ∀ x ∈ Γ.1, act M.W (row l e) x ∈ U.1}
  zero_mem' x _ := by
    rw [show act M.W (row 0 e) x = 0 from funext fun _ => by simp [act_apply, row]]; exact zero_mem _
  add_mem' {a b} ha hb x h := by
    rw [show act M.W (row (a + b) e) x = act M.W (row a e) x + act M.W (row b e) x from funext fun _ => by
      simp [act_apply, row, add_smul, Finset.sum_add_distrib]]
    exact add_mem (ha x h) (hb x h)
  smul_mem' c a ha x h := by
    rw [show act M.W (row (c • a) e) x = c • act M.W (row a e) x from funext fun _ => by
      simp [act_apply, row, mul_smul, Finset.smul_sum]]
    exact Submodule.smul_mem _ _ (ha x h)
theorem mem_carrier_iff_map_row_le {e : ℕ} {Γ : M.Sub (Fin e)} {U l} : l ∈ car Γ U ↔ Γ.map (row l e) ≤ U :=
  ⟨fun h => by rintro _ ⟨x, a, rfl⟩; exact h x a, fun h x a => h ⟨x, a, rfl⟩⟩
variable {D : Data M k} (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v))
include hg
theorem der {s : K} (o : D.Off (s, 1)) (e j : ℕ) (hj : (j.factorial : K) ≠ 0) :
    leval s ∘ₗ hasseDeriv j ∈ car (D.Gam e) ((D.Gam (e + k * j)).map (evRow (s, 1) _)) := by
  have bs : ∀ (a : K) e i, bas !![1, a; 0, 1] e i = (X + C a) ^ i := fun a e i => by simp [bas, rowLinearForm]
  have gv : ∀ v, D.g v = !![1, (v : K) + 1; 0, 1] := fun v => by
    rw [hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [intCastMatrix₂, gz]
  let P : K[X] := ∏ v : Fin k, (X + C ((v : K) + 1))
  let τ : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K (P ^ j) ∘ₗ derivative ^ j
  have τe : ∀ a i, τ ((X + C a) ^ i) = P ^ j * (i.descFactorial j • (X + C a) ^ (i - j)) := fun a i => by
    rw [← iterate_derivative_X_add_pow, ← Module.End.pow_apply]; rfl
  have dg : ∀ s : Finset (Fin k), ((∏ v ∈ s, (X + C ((v : K) + 1))) ^ j).natDegree ≤ k * j := fun s => by
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left _ ((natDegree_prod_le _ _).trans ?_)).trans (mul_comm _ _).le)
    simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact s.card_le_univ.trans (Fintype.card_fin _).le
  have m : (D.Gam e).map (opMat τ e (e + k * j)) ≤ D.Gam (e + k * j) := le_iInf fun v =>
    (Sub.map_mono _ (iInf_le _ v)).trans (flag_map_le_flag (A := fun j : ℕ => (D.z v).step (D.R v - j))
      (A' := fun j : ℕ => (D.z v).step (D.R v - j)) _ (D.det v) τ id
      (fun i r l => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 l) _)) fun i l =>
        ⟨i.descFactorial j • (∏ w ∈ Finset.univ.erase v, (X + C ((w : K) + 1))) ^ j,
          low_of_lt ((natDegree_smul_le _ _).trans_lt ((dg _).trans_lt (by change _ < e + k * j - i; omega))), by
          rw [gv, bs, τe, show rowLinearForm !![1, (v : K) + 1; 0, 1] 0 = X + C ((v : K) + 1) by simp [rowLinearForm]]
          exact pid (Finset.mul_prod_erase _ _ (Finset.mem_univ v)) i j⟩)
  have c : P.eval s ^ j * j.factorial ≠ 0 := mul_ne_zero (pow_ne_zero _ (by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [lin_eq hg] using o.2 v)) hj
  rw [← Submodule.smul_mem_iff _ c, show (P.eval s ^ j * j.factorial) • (leval s ∘ₗ hasseDeriv j) = leval s ∘ₗ τ from
    LinearMap.ext fun f => by
      have := congrFun (factorial_smul_hasseDeriv (R := K) j) f
      simp [τ, Module.End.pow_apply, ← this, mul_assoc], mem_carrier_iff_map_row_le, ← row_mul (e' := e + k * j) _ _ fun i l => by
      have := τe 0 i
      rw [C_0, add_zero] at this
      exact this ▸ low_mul (dg _) (low_of_lt ((natDegree_smul_le _ _).trans_lt (by rw [natDegree_X_pow]; omega))) le_rfl,
    ← Sub.map_map, show row (leval s) _ = evRow (s, 1) _ from by ext; simp [row, evRow]]
  exact Sub.map_mono _ m
omit hg in
theorem taylor_nil {N : Matrix B B K} {i : ℕ} (h : N ^ i = 0) (s : K) (f : K[X]) :
    aeval (s • (1 : Matrix B B K) + N) f = ∑ r ∈ Finset.range i, (hasseDeriv r f).eval s • N ^ r := by
  have : aeval (s • (1 : Matrix B B K) + N) f = aeval N (taylor s f) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, add_comm]
  rw [this, aeval_eq_sum_range' (n := (taylor s f).natDegree + 1 + i) (by omega)]
  simp only [taylor_coeff]
  exact (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ a => by
    rw [pow_eq_zero_of_le (by simpa using a) h, _root_.smul_zero]).symm
variable [Infinite K]
theorem sec {i : ℕ} (hi : ∀ r < i, (r.factorial : K) ≠ 0) (c : ℝ) {n : ℕ} (hn : 2 * D.RR + 1 ≤ n) : ∃ Γ : M.Sub (Fin n),
    ((n : ℝ) - (2 * D.RR + 1)) * val ((D.hn.fib (1, 0)).step c) ≤ lg Γ ∧
    ∀ (B : Type) [Fintype B] [DecidableEq B] (N : Matrix B B K) (s : K) (i' : ℕ), i' < i → N ^ (i' + 1) = 0 → D.Off (s, 1) → ∀ x y,
      Γ.map (fun (_ : Unit) (m : Fin n) => ((s • (1 : Matrix B B K) + N) ^ (m : ℕ)) x y) ≤ (D.hn.fib (s, 1)).step (c - k * i') := by
  set e := min (D.idx c) (2 * D.RR + 1) with he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ n from (min_le_right _ _).trans hn)
  refine ⟨D.GeneratedSections e (e + j), ?_, fun B _ _ N s i' l hN o x y => ?_⟩
  · have o : D.Off (1, 0) := ⟨by simp, fun v => by simp [Data.lin, hg, intCastMatrix₂, gz]⟩
    have l : val ((D.hn.fib (1, 0)).step c) = D.rho e := by
      rw [D.hnCurve_fiber_of_off o, D.fib_step o, ← D.length_eval_sections o]
      rcases le_total (D.idx c) (2 * D.RR + 1) with l | l
      · rw [he, min_eq_left l]; rfl
      · rw [he, min_eq_right l, D.ev_Gam_top o l, D.ev_Gam_top o (Nat.lt_succ_self _)]; rfl
    have r0 : 0 ≤ D.rho e := l ▸ RkLat.val_nonneg _
    have g0 : 0 ≤ lg (D.Gam e) := RkLat.val_nonneg (D.Gam e)
    have em : (e : ℝ) ≤ 2 * D.RR + 1 := by exact_mod_cast min_le_right _ _
    rw [l, D.length_GammaJ]
    push_cast
    nlinarith
  let ev : K[X] →ₗ[K] K := entryLinearMap K K x y ∘ₗ (aeval (s • (1 : Matrix B B K) + N)).toLinearMap
  rw [show (fun (_ : Unit) (m : Fin (e + j)) => ((s • (1 : Matrix B B K) + N) ^ (m : ℕ)) x y) = row ev _ from by ext; simp [row, ev]]
  refine Sub.map_le_iff.2 (iSup_le fun a => Sub.map_le_iff.1 ?_)
  rw [Sub.map_map, mulBy_eq, row_mul _ _ fun r l => low_mul (natDegree_X_pow_le _) (low_X_pow l) (by have := a.2; omega), ← mem_carrier_iff_map_row_le,
    show ev ∘ₗ LinearMap.mulLeft K (X ^ (a : ℕ)) = ∑ r ∈ Finset.range (i' + 1),
      ((s • (1 : Matrix B B K) + N) ^ (a : ℕ) * N ^ r) x y • (leval s ∘ₗ hasseDeriv r) from LinearMap.ext fun f => by
      change (aeval (s • (1 : Matrix B B K) + N) (X ^ (a : ℕ) * f)) x y = _
      rw [map_mul, map_pow, aeval_X, taylor_nil hN s f, Finset.mul_sum, Matrix.sum_apply, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]; simp]
  rcases e.eq_zero_or_pos with e0 | e0
  · have : ∀ e, e = 0 → ∀ l U, l ∈ car (D.Gam e) U := by
      rintro _ rfl l U x _
      rw [Subsingleton.elim x 0, map_zero]; exact zero_mem _
    exact this e e0 _ _
  refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (mem_carrier_iff_map_row_le.2 ((mem_carrier_iff_map_row_le.1
    (der hg o e r (hi r (by have := Finset.mem_range.1 hr; omega)))).trans ?_))
  rw [D.hnCurve_fiber_of_off o, D.fib_step o]
  refine D.ev_Gam_mono o.1 ?_
  have := Nat.mul_le_mul_left k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
  have e₁ : e ≤ D.idx c := min_le_left _ _
  rw [Data.idx] at e₁ ⊢
  rw [← Nat.cast_mul, Int.ceil_sub_natCast]
  omega
end Li

end JetModuleSystems.U
